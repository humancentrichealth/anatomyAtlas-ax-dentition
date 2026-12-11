# Copyright (c) 2026 Timothy Charles Holborn
# CC BY-NC-ND 4.0 https://creativecommons.org/licenses/by-nc-nd/4.0/
"""Wave 71 adult dental arches, adapted through Wave 64 from the Wave 59 DIG-ENTERIC author."""
from datetime import datetime,timezone
from hashlib import sha256
from math import acos,atan2,cos,degrees,hypot,pi,sin,sqrt,exp
from pathlib import Path
from shutil import copyfile
from struct import unpack_from
from time import sleep
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict, deque, Counter
from itertools import pairwise, product
import io,json,os,subprocess,re,sys

HERE = Path(__file__).resolve().parent
SYNTH = Path(r"C:\github\synth\target-prod\debug\synth.exe")
SYNTH_SHA = "8f482ddbda9bf10644d927b88e6f6a25159f6f4ace2f8bcd087a06382a177e04"
JOB = "AX-DENTITION"
PRODUCER = "w71-p6-dental-arches-pulp-patency"
NS = "https://schema.qualiadb.org/medical-atlas#"
ASSET_IRI = "urn:qualia:anatomy:medical-atlas:dental:adult-reference:adult-maxillary-and-mandibular-dental-arches-periodontal-ligament-and-pulp-chambers-skl2:r3"
SLUG = ASSET_IRI.split(":")[-2]
RUN = os.environ.get("DENTAL_CANDIDATE", "canonical")
WALL = ASSET_IRI + "#dental-and-alveolar-wall"
RIGHTS = "Copyright (c) 2026 Timothy Charles Holborn"
LICENSE = "CC BY-NC-ND 4.0"
LICENSE_IRI = "https://creativecommons.org/licenses/by-nc-nd/4.0/"
HEADER = f"# {RIGHTS}\n# {LICENSE} {LICENSE_IRI}\n"
VAULT_FMA = Path(r"C:\github\ontology\biomedical\FMA\fma.q42")
VAULT_UBERON = Path(r"C:\github\ontology\biomedical\uberon\uberon.q42")
TITLE = "Adult maxillary and mandibular dental arches, periodontal ligament and pulp chambers"
CAVITY_LABELS = ("Coronal pulp chamber lumen", "Radicular root canal lumen")
NAMED_CAVITY_FRAGMENTS = ("#coronal-pulp-chamber-lumen", "#radicular-root-canal-lumen")
CAVITIES = [ASSET_IRI+part for part in NAMED_CAVITY_FRAGMENTS]
# X patient left, Y superior, Z anterior. Analytic control coordinates are millimetres.
CARDINAL_CONTROLS = {
    "panoramic-coronal-arch": (0,0,1,.0054),
    "sagittal-incisor-molar": (1,0,0,-.00405),
}
PLANES = (
    ("oblique-coronal-first-molar-pulp", (0,.5144957554275266,.8574929257125443,.0019293590828532248), 0, "Oblique coronal section through the bilateral maxillary first molar pulp chambers"),
    ("axial-pulp-chambers", (0,1,0,-.0052), 0, "Axial section through upper coronal pulp chambers"),
    ("oblique-transverse-upper-radicular", (.014992438221894668,.9994958814596445,-.027985884680870047,-.01029480757903434), 1, "Oblique near-transverse section through upper radicular pulp"),
)
SECTION_MAPPING = {
    "oblique-coronal-first-molar-pulp": ("panoramic-coronal-arch", "Exact coronal control intersects both chamber and radicular regions of each first molar"),
    "axial-pulp-chambers": ("axial-pulp-chambers", "Prescribed axial section at the coronal teaching level"),
    "oblique-transverse-upper-radicular": ("sagittal-incisor-molar", "Longitudinal sagittal control intersects both chamber and radicular regions; near-transverse oblique section isolates radicular tissue"),
}

REFERENCES = (
    ("maxillary-tooth",12516,"Tooth","0003267","tooth of upper jaw"),
    ("mandibular-tooth",12516,"Tooth","0003268","tooth of lower jaw"),
    ("dental-pulp",55631,"Dental pulp","0001754","dental pulp"),
)
SOURCES = (
    ("https://pmc.ncbi.nlm.nih.gov/articles/PMC11854075/",2025,"Micro-CT study of permanent maxillary central incisors, supporting a dominant narrowing main canal and documenting morphological variation."),
    ("https://pmc.ncbi.nlm.nih.gov/articles/PMC10068546/",2023,"Permanent maxillary first-molar micro-CT study identifying distinct canal orifices at the chamber floor; branching exceeds the scope of this reference mesh."),
)
OVERLAY_INPUTS = (
    ("source.vibe","vibe","authoring/source.vibe"), ("element.n3","n3","semantics/element.n3"),
    ("element.q42","q42","semantics/element.q42"), (f"{SLUG}.q42","q42",f"semantics/{SLUG}.q42"),
    ("element.shacl.ttl","ttl","semantics/element.shacl.ttl"), ("element.shex","shex","semantics/element.shex"),
    ("partonomy-rules.n3","n3","semantics/partonomy-rules.n3"), ("rights/authorship.n3","n3","rights/authorship.n3"),
    ("manifest.q42.yaml","yaml","manifest.q42.yaml"), ("species.md","md","species.md"),
)
# Symmetric reference dentitions, eight tooth positions per quadrant.
ARCH = [(4.05,21.0),(11.3,19.4),(17.5,16.0),(22.1,10.4),
        (25.4,3.7),(28.1,-5.4),(29.8,-16.2),(31.3,-27.0)]
TOOTH_FORMS = [
    (3.60,2.55,11.0,2,1.70,1.0),(3.25,2.43,11.0,2,1.45,1.0),
    (3.42,3.01,14.0,1,1.64,1.36),(3.30,3.58,11.7,2,1.73,1.56),
    (3.52,3.78,11.2,2,1.82,1.61),(4.57,4.72,11.0,4,2.90,2.91),
    (4.43,4.69,10.7,4,2.58,2.58),(4.34,4.60,9.5,3,2.42,2.54),
]
OPEN_APICAL_FIRST_MOLAR = os.environ.get('DENTAL_OPEN_FIRST_MOLAR') == '1'

def tooth_frame(index, side, jaw):
    x,z=ARCH[index]
    direction=((ARCH[min(7,index+1)][0]-ARCH[max(0,index-1)][0]),
               (ARCH[min(7,index+1)][1]-ARCH[max(0,index-1)][1]))
    d=sqrt(sum(v*v for v in direction))
    return (side*(x-(1.05 if jaw<0 else 0)), z-(1 if jaw<0 else 0),
            direction[0]/d, direction[1]/d)

def tooth(index, side, jaw, interior=False, stations_override=None):
    x,z,ux,uz=tooth_frame(index,side,jaw)
    a,b,root,cusps,pa,pb=TOOTH_FORMS[index]
    a *= .92
    if jaw<0:
        a *= .76 if index==0 else .96
        b *= .94
    # Cervical constriction and divergent buccolingual crown/root proportions.
    if interior:
        stations=[(3.65,.24),(4.15,.83),(5.1,1),(6.25,.94),(7.25,.76),
                  (8.2,.55),(9.7,.47),(11.4,.40),(13.4,.34),(15.1,.26),(16.5,.13)]
    else:
        stations=[(1.1,.47),(1.55,.82),(2.35,1.00),(3.7,1.01),(5.5,.96),
                  (7.20,.80),(8.3,.67),(9.7,.70),(11.2,.65),(13.6,.57),
                  (16.1,.42),(18.0+max(0,root-11),.27),(19.2+max(0,root-11),.10)]
    if stations_override is not None:
        stations=stations_override
    rings=[]
    for y,k in stations:
        row=[]
        for j in range(16):
            t=jaw*side*2*pi*j/16
            cusp=cos(cusps*t+.35)
            crown=max(0,1-(y-1.1)/5.1)
            ridge=crown*(.10*cusp+.055*cos(2*t))
            lobe=max(0,min(1,(y-8.1)/4.0))*(.17*cos(2*t) if index>=5 else .075*cos(2*t-.35))
            if interior:
                d1=pa*k*cos(t)*(1+.06*cusp)*(.75 if jaw<0 else 1)
                d2=pb*k*sin(t)*(1+.06*cusp)*(.86 if jaw<0 else 1)
                h=y
            else:
                d1=a*k*cos(t)*(1+ridge+lobe)
                d2=b*k*sin(t)*(1+ridge+lobe)
                h=y-(.55 if index>=3 else .32)*cusp*crown
            bend=max(0,y-8)*.085
            X=x+side*(ux*d1-uz*d2+bend)
            Z=z+uz*d1+ux*d2-.045*max(0,y-8)
            row.append(tuple(v/1000 for v in (X,jaw*h,Z)))
        rings.append(row)
    return rings

def open_apical_geometry(index,side,jaw):
    """Cubic outer tooth/rim/inner pulp loft, with the narrowed apical tip left open."""
    outer=tooth(index,side,jaw)
    cavity=tooth(index,side,jaw,True)
    scale=.74 if index>=5 else 1
    extension=tooth(index,side,jaw,True,
                    [(17.5,.115*scale),(18.4,.090*scale),(19.10,.085*scale),(19.20,.084*scale)])
    lip=tooth(index,side,jaw,False,[(19.245,.072),(19.242,.059),(19.22,.047)])
    pulp=[*cavity,*extension]
    return [*outer,*lip,*reversed(pulp)],pulp

def ridge(jaw, medial):
    # Two distinct cortical flanges border the sockets without crossing the modeled root envelope.
    path=[(-x,z) for x,z in reversed(ARCH)]+ARCH
    rings=[]
    for i,(x,z) in enumerate(path):
        u=path[max(0,i-1)]
        v=path[min(i+1,len(path)-1)]
        tx,tz=v[0]-u[0],v[1]-u[1]
        norm=sqrt(tx*tx+tz*tz)
        nx,nz=-tz/norm,tx/norm
        polarity=-1 if medial else 1
        setback=(6.35 if i<4 or i>=12 else 5.30)*polarity
        radius=.93 if medial else 1.24
        taper=.55 if i in (0,len(path)-1) else 1
        row=[]
        for j in range(16):
            t=2*pi*j/16
            axial=(4.3 if medial else 4.6)*taper*sin(t)
            y=17.7+axial+.88*cos(i*pi)+.45*cos(i*2*pi/7)
            r=setback+radius*taper*cos(t)
            row.append(tuple(v/1000 for v in (x+nx*r,jaw*y,z+nz*r-(1 if jaw<0 else 0))))
        rings.append(row)
    if jaw<0:
        rings=[list(reversed(row)) for row in rings]
    return rings

def assemble_vibe(name, keys):
    parts = ",".join(f'{{key: "{key}", mesh: {key}}}' for key in keys)
    return f'let {name} = capability.invoke("hypermedia.manifold.sweep_assembly_profile", {{title: "{name}", parts: [{parts}]}});'

def collar_parts():
    parts=[]
    for jaw in (1,-1):
        for side in (-1,1):
            for i in (0,5):
                x,z,ux,uz=tooth_frame(i,side,jaw)
                y=9.1 if i==0 else 10.6
                major=(.00275 if jaw>0 else .00262) if i==0 else .00392
                minor=.00027 if i==0 else .00031
                radial_scale=.79 if i==0 else 1.02
                # The major x direction follows the local mesiodistal arch tangent.
                yaw=atan2(-uz,side*ux)
                parts.append('{key: "collar_'+str(len(parts))+'", shape: "torus", '
                    f'radius: {major}, minor_radius: {minor}, scale: [1,1.65,{radial_scale}], '
                    f'rotation: [0,{yaw},0], translation: [{(x+side*(y-8)*.085)/1000},{jaw*y/1000},{(z-(y-8)*.045)/1000}]'+'}')
    return parts

def mixed_assembly(name, meshes, parts):
    bodies=[f'{{key: "{key}", mesh: {key}}}' for key in meshes]
    return f'let {name} = capability.invoke("hypermedia.manifold.sweep_assembly_profile", {{title: "{name}", parts: [{",".join(bodies+parts)}]}});'

def sculpt_vibe():
    rows=[HEADER.replace("# ","// "), 'requires [capability("capability.invoke")];']
    teeth=[]
    dissection=[]
    walls=[]
    cutters=[]
    for j,jaw in enumerate((1,-1)):
        for sd,side in enumerate((-1,1)):
            for i in range(8):
                key=f'tooth_{j}_{sd}_{i}'
                outer=key+"_solid"
                cutter=key+"_pulp"
                if OPEN_APICAL_FIRST_MOLAR and (i,side,jaw)==(5,1,1):
                    shell,pulp=open_apical_geometry(i,side,jaw)
                    rows.append(loft_invoke(key,vibe_sections(shell)))
                    rows.append(loft_invoke(cutter,vibe_sections(pulp)))
                    cutters.append(cutter)
                else:
                    rows.append(loft_invoke(outer,vibe_sections(tooth(i,side,jaw))))
                    rows.append(loft_invoke(cutter,vibe_sections(tooth(i,side,jaw,True))))
                    rows.append(difference_invoke(key,outer,cutter))
                    cutters.append(cutter)
                teeth.append(key)
                if sd==1 and i in (0,5):
                    dissection.append(key)
    for u,jaw in enumerate((1,-1)):
        for v,med in enumerate((True,False)):
            key=f'alveolar_flange_{u}_{v}'
            rows.append(loft_invoke(key,vibe_sections(ridge(jaw,med))))
            walls.append(key)
    rows.append(mixed_assembly("arches",(*teeth,*walls),collar_parts()))
    rows.append(mixed_assembly("exposure",dissection,[p for i,p in enumerate(collar_parts()) if i%4>=2]))
    rows.append('let wall_mesh = capability.invoke("hypermedia.manifold.realize_instances", {instances: {prototype: arches.mesh, points: [[0,0,0]]}});')
    rows.append(assemble_vibe("pulp_cast_assembly",cutters))
    return "\n".join(rows)+"\n"



def plane_audit(name, plane):
    roster,reason=SECTION_MAPPING[name]
    reference=CARDINAL_CONTROLS.get(roster,plane)
    angle=degrees(acos(min(1,abs(sum(a*b for a,b in zip(reference[:3],plane[:3]))))))
    return roster,reason,angle

def heartbeat():
    folder = HERE / RUN
    folder.mkdir(parents=True,exist_ok=True)
    (folder/"heartbeat.txt").write_text(HEADER+datetime.now(timezone.utc).isoformat()+"\n",encoding="utf-8")

def package_dir():
    return HERE/RUN

def compile_mesh(variable, mesh, entity):
    return f'let {variable} = capability.invoke("hypermedia.manifold.compile_10d", {{mesh: {mesh}, entity_iri: "{ASSET_IRI}#{entity}"}});'

def file_bank(rows, entries):
    return "\n".join(rows) + "\nlet mut asset = {files: [\n" + ",\n".join(
        f'{{key: "{key}", resource: {handle}}}' for key,handle in entries.items()
    ) + "\n]};\n"

def preflight(vibe):
    forbidden = r'seal_leaf_assembly_10d|compile_vertebrate_anatomy_10d|import_mesh|fovea_cutter|op\s*:\s*"union"|scale\s*:\s*\[\s*-1'
    if re.search(forbidden,vibe) or re.search(r'anatomy-wave71-[^/"]*\.q42',vibe):
        raise ValueError("Generated Vibe failed native operation and locality preflight")

def run_native_source(folder,vibe):
    write_text(folder/"source.vibe",vibe)
    preflight((folder/"source.vibe").read_text(encoding="utf-8"))
    hmc = folder/"source-leaf.hmc"
    if not hmc.exists():
        native(folder,["produce","--profile","files","--quality-profile","production16",
            "--source",folder/"source.vibe","--out",hmc,"--export-dir",folder/"export"],
            folder/"produce.log")
    return folder/"export"

def sha(path):
    return sha256(Path(path).read_bytes()).hexdigest()

def pin(path, expected=None):
    actual = sha(path)
    if expected and actual != expected:
        raise SystemExit(f"digest mismatch {path}\n expected {expected}\n actual   {actual}")
    return {"path": Path(path).as_posix(), "sha256": actual, "bytes": Path(path).stat().st_size}

def write_text(path, text, overwrite=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        prior = path.read_text(encoding="utf-8")
        if prior != text and not overwrite:
            raise SystemExit(f"refusing to overwrite differing {path}")
        if prior == text:
            return pin(path)
    path.write_text(text, encoding="utf-8", newline="\n")
    return pin(path)

def write_json(path, doc, overwrite=False):
    return write_text(path, json.dumps(doc, indent=2, ensure_ascii=False) + "\n", overwrite=overwrite)

def fmt(value):
    text = f"{value:.9f}".rstrip("0").rstrip(".")
    if text == "-0":
        return "0"
    return text

def vibe_sections(rings):
    rows = []
    for ring_pts in rings:
        body = ",".join("[" + ",".join(fmt(axis) for axis in point) + "]" for point in ring_pts)
        rows.append("[" + body + "]")
    return ",\n".join(rows)

def loft_invoke(name, sections, interpolation="cubic"):
    samples = int(os.environ.get("DENTAL_LOFT_SAMPLES", "2"))
    if samples not in (1,2):
        raise ValueError("Unsupported dental loft sampling")
    return f"""let {name} = capability.invoke("hypermedia.manifold.loft", {{
    sections: [
{sections}
    ],
    interpolation: "{interpolation}",
    samples: {samples},
    caps: true
}});"""

def difference_invoke(name, a, b):
    return f"""let {name} = capability.invoke("hypermedia.manifold.boolean_3d", {{
    a: {a}, b: {b}, op: "difference"
}});"""

def identity_from_10d(path):
    data = Path(path).read_bytes()
    if data[:6] != b"10d\0\2\0":
        raise SystemExit(f"not a v2 10d: {path}")
    table, count = unpack_from("<II", data, 56)
    sections = {}
    for j in range(count):
        row = table + 24 * j
        kind = data[row]
        offset, size = unpack_from("<II", data, row + 4)
        sections[kind] = data[offset : offset + size]
    mid = sections.get(15, b"")
    fields = {}
    for j in range(112, len(mid), 48):
        kind = unpack_from("<H", mid, j + 8)[0]
        section = unpack_from("<I", mid, j + 20)[0]
        offset, size = unpack_from("<QQ", mid, j + 28)
        fields.setdefault(kind, []).append(sections.get(section, b"")[offset : offset + size])
    holo = fields.get(0x306, [b""])[0]
    sdfb = fields.get(0x307, [b""])[0]
    cbld = fields.get(0x305, [b""])[0]
    mesh = sections.get(1, b"")
    mesh_vertices = unpack_from("<I", mesh, 4)[0] if len(mesh) >= 12 else 0
    mesh_triangles = unpack_from("<I", mesh, 8)[0] if len(mesh) >= 12 else 0
    blob = data
    return {
        "sha256": sha256(data).hexdigest(),
        "archetype_entity_id": mid[16:32].hex() if len(mid) >= 32 else None,
        "bytes": len(data),
        "typed": {f"0x{kind:03x}": len(payloads) for kind, payloads in sorted(fields.items())},
        "section_types": {f"0x{kind:02x}": len(payload) for kind, payload in sorted(sections.items())},
        "has_sdfb": 0x307 in fields or 24 in sections,
        "has_holo": 0x306 in fields and holo[:4] == b"HOLO",
        "has_cbld": 0x305 in fields,
        "has_aref": 0x301 in fields,
        "has_iovr": 0x302 in fields,
        "has_inst": 0x303 in fields,
        "has_skl2": 0x10 in sections,
        "holo_magic": holo[:4].decode("ascii", errors="replace") if holo else None,
        "sdfb_magic": sdfb[:4].decode("ascii", errors="replace") if sdfb else (
            sections.get(24, b"")[:4].decode("ascii", errors="replace") if 24 in sections else None
        ),
        "cbld_magic": cbld[:4].decode("ascii", errors="replace") if cbld else None,
        "inline_mesh": 1 in sections,
        "mesh_vertex_count": mesh_vertices,
        "mesh_triangle_count": mesh_triangles,
    }

def gpu_busy(text):
    lowered = (text or "").lower()
    return any(
        token in lowered
        for token in (
            "gpu busy",
            "gpu is busy",
            "device busy",
            "resource busy",
            "slot busy",
            "in use by another",
            "vk_error_device_lost",
            "vk_not_ready",
            "failed to create device",
            "queue is busy",
        )
    )

def native(cwd, args, log=None, timeout=3600, check=True, gpu=False):
    heartbeat()
    if sha(SYNTH) != SYNTH_SHA:
        raise SystemExit("synth.exe digest is not 0.0.41.21")
    env = os.environ.copy()
    env["SYNTH_INPUT_ROOT"] = r"C:\github"
    env["SYNTH_OUTPUT_ROOT"] = str(HERE)
    command = [str(SYNTH), *map(str, args)]
    delays = (0, 120, 180) if gpu else (0,)
    last = None
    for attempt, delay in enumerate(delays):
        heartbeat()
        if delay:
            sleep(delay)
        if log is None:
            result = subprocess.run(
                command, cwd=cwd, env=env, timeout=timeout, capture_output=True, encoding="utf-8"
            )
            text = (result.stdout or "") + "\n" + (result.stderr or "")
        else:
            log.parent.mkdir(parents=True, exist_ok=True)
            mode = "wb" if attempt == 0 else "ab"
            with log.open(mode) as handle:
                if attempt:
                    handle.write(f"\n--- GPU retry after {delay}s ---\n".encode("utf-8"))
                result = subprocess.run(
                    command, cwd=cwd, env=env, timeout=timeout, stdout=handle, stderr=subprocess.STDOUT
                )
            text = log.read_text(encoding="utf-8", errors="replace") if result.returncode else ""
        last = result
        if result.returncode == 0:
            return result
        if not gpu or not gpu_busy(text) or attempt == len(delays) - 1:
            if check:
                raise subprocess.CalledProcessError(result.returncode, command, output=text)
            return result
    return last

def read_label(vault, iri, label):
    query = ("SELECT ?p ?label WHERE { "
             f"<{iri}> ?p ?label }}")
    result = native(HERE,["sparql","--vault",vault,"--query",query,"--format","json","--limit",180])
    bindings = json.loads(result.stdout).get("bindings",[])
    labels = [str(row["?label"]).removesuffix("@en") for row in bindings
              if str(row.get("?p","")).endswith(("#label","preferred_name","hasExactSynonym"))]
    if label.casefold() not in {x.casefold() for x in labels}:
        raise ValueError(f"Missing {label} at {iri}: {labels}")
    return {"vault":pin(vault),"iri":iri,"requiredLabel":label,"returnedLabels":labels}

def confirm_identity():
    return [read_label(vault,iri,label) for key,fma,fl,uberon,ul in REFERENCES
            for vault,iri,label in (
                (VAULT_FMA,f"http://purl.org/sig/ont/fma/fma{fma}",fl),
                (VAULT_UBERON,f"http://purl.obolibrary.org/obo/UBERON_{uberon}",ul),
            )]

def sparql_read(folder,vault,query):
    native_result = native(folder,["sparql","--vault",vault,"--query",query,"--format","json","--limit",1000])
    result = json.loads(native_result.stdout)
    return result.get("bindings",[])

def mesh_sections(path):
    """Read canonical quantized vertices and the native index buffer."""
    data = path.read_bytes()
    table, count = unpack_from("<II",data,56)
    start, length = next(
        unpack_from("<II", data, table+24*i+4) for i in range(count)
        if data[table+24*i] == 1
    )
    mesh = data[start:start+length]
    flags, verts, tris = unpack_from("<H2xII",mesh,0)
    positions = [unpack_from("<3H",mesh,40+6*i) for i in range(verts)]
    face_format = "<3H" if flags & 1 else "<3I"
    width = 6 if flags & 1 else 12
    faces = [unpack_from(face_format,mesh,40+6*verts+width*j) for j in range(tris)]
    mins = unpack_from("<3f",mesh,12)
    maxs = unpack_from("<3f",mesh,24)
    return positions, faces, mins, maxs

def cut_contours(surface, plane):
    """Measure closed cavity contours in the native triangle surface."""
    pivot = max(range(3), key=lambda axis: abs(plane[axis]))
    axes = [axis for axis in range(3) if axis != pivot]
    graph = defaultdict(set)
    for triangle in surface:
        values = [sum(p[i]*plane[i] for i in range(3)) + plane[3] for p in triangle]
        hits = set()
        for i in range(3):
            j = (i + 1) % 3
            if (values[i] < 0) == (values[j] < 0):
                continue
            t = values[i] / (values[i] - values[j])
            hits.add(tuple(round((triangle[i][axis] + t*(triangle[j][axis] - triangle[i][axis])) * 1e8)
                           for axis in axes))
        if len(hits) == 2:
            first, second = hits
            graph[first].add(second)
            graph[second].add(first)
    remaining = set(graph)
    loops = []
    open_vertices = sum(len(neighbors) != 2 for neighbors in graph.values())
    while remaining:
        first = min(remaining)
        stack, component = [first], {first}
        while stack:
            point = stack.pop()
            unseen = graph[point] - component
            component.update(unseen)
            stack.extend(unseen)
        remaining.difference_update(component)
        if len(component) < 3 or any(len(graph[point]) != 2 for point in component):
            continue
        points, visited = [first], {first}
        previous, point = first, min(graph[first])
        while point not in visited:
            points.append(point)
            visited.add(point)
            following, = graph[point] - {previous}
            previous, point = point, following
        if point != first or visited != component:
            raise ValueError("Closed mesh section failed to trace a simple polygon")
        pairs = list(zip(points, points[1:] + points[:1]))
        moments = [(a[0]*b[1]-a[1]*b[0], a, b) for a, b in pairs]
        twice_area = sum(c for c, _, _ in moments)
        if abs(twice_area) < 1:
            continue
        xyz = [0.0, 0.0, 0.0]
        for k, axis in enumerate(axes):
            xyz[axis] = sum(c*(a[k]+b[k]) for c, a, b in moments) * 1e-8 / (3*twice_area)
        xyz[pivot] = -(plane[3] + sum(plane[axis]*xyz[axis] for axis in axes)) / plane[pivot]
        area = abs(twice_area) * 0.5 * 1e-10 / abs(plane[pivot])
        source_points = []
        for px, py in points:
            point3 = [0.0,0.0,0.0]
            point3[axes[0]], point3[axes[1]] = px*1e-8, py*1e-8
            point3[pivot] = -(plane[3] + sum(plane[i]*point3[i] for i in axes))/plane[pivot]
            source_points.append(point3)
        loops.append((points, {"centroidM": xyz, "areaMm2": area, "boundsM": [[min(p[i] for p in source_points) for i in range(3)], [max(p[i] for p in source_points) for i in range(3)]]}))

    def contains(polygon, point):
        x, y = point
        inside = False
        for p, q in zip(polygon, polygon[1:] + polygon[:1]):
            if (p[1] > y) != (q[1] > y):
                inside ^= x < p[0] + (q[0] - p[0]) * (y - p[1]) / (q[1] - p[1])
        return inside

    cavities = [meta for polygon, meta in loops
                if sum(contains(outer, polygon[0]) for outer, other in loops
                       if other["areaMm2"] > meta["areaMm2"]) % 2]
    return {"openVertices": open_vertices, "wallAndCavityContourCount": len(loops), "cavities": cavities}

def mesh_surface(path):
    quantized,faces,lo,hi = mesh_sections(path)
    points = [tuple(a+(b-a)*q/65535 for q,a,b in zip(p,lo,hi)) for p in quantized]
    return [tuple(points[i] for i in tri) for tri in faces]

def topology_probe(path):
    vertices,faces,lo,hi = mesh_sections(path)
    counts = Counter()
    signs = Counter()
    adjacent = defaultdict(set)
    degenerate = 0
    for f in faces:
        triangle = [vertices[i] for i in f]
        if len(set(triangle))<3:
            degenerate += 1
            continue
        for a,b in zip(triangle,triangle[1:]+triangle[:1]):
            edge = tuple(sorted((a,b)))
            counts[edge] += 1
            signs[edge] += 1 if a<b else -1
            adjacent[a].add(b)
            adjacent[b].add(a)
    unseen = set(adjacent)
    components = []
    lookup = {}
    while unseen:
        root = unseen.pop()
        stack = [root]
        component = [root]
        index = len(components)
        lookup[root] = index
        while stack:
            point=stack.pop()
            fresh = adjacent[point]&unseen
            stack.extend(fresh)
            component.extend(fresh)
            lookup.update((p,index) for p in fresh)
            unseen.difference_update(fresh)
        bounds = [[lo[a]+(hi[a]-lo[a])*func(q[a] for q in component)/65535 for a in range(3)]
                  for func in (min,max)]
        components.append({"vertices":len(component),"boundsM":bounds,"signedVolumeMm3":0.0,
                           "openEdges":0,"nonmanifoldEdges":0,"windingDefects":0})
    for (a,b),count in counts.items():
        comp = components[lookup[a]]
        comp["openEdges"] += count==1
        comp["nonmanifoldEdges"] += count>2
        comp["windingDefects"] += signs[(a,b)]!=0
    for a,b,c in mesh_surface(path):
        q = tuple(round((v-u)*65535/(w-u)) for v,u,w in zip(a,lo,hi))
        cross = (b[1]*c[2]-b[2]*c[1], b[2]*c[0]-b[0]*c[2], b[0]*c[1]-b[1]*c[0])
        components[lookup[q]]["signedVolumeMm3"] += 1e9*sum(x*y for x,y in zip(a,cross))/6
    negative = sum(c["signedVolumeMm3"]<0 for c in components)
    strict = degenerate==0 and all(
        not(c["openEdges"] or c["nonmanifoldEdges"] or c["windingDefects"]) for c in components)
    return {"triangles":len(faces),"degenerateTriangles":degenerate,"components":components,
            "negativeComponents":negative,"pass":strict}

def verify_skl2_cavity_children(leaf):
    data=section_bytes(leaf,16)
    cbld=section_bytes(leaf,8)
    version,_,count=unpack_from("<HHH",data,4)
    assert data[:4]==b"SKL2" and version==2 and count==6
    labels=[(ASSET_IRI+"#maxillomandibular-occlusal-root",65535),*((iri,0) for iri in CAVITIES)]
    entries=[]
    for iri,parent in labels:
        digest=0xcbf29ce484222325
        for value in iri.encode("utf-8"):
            digest=((digest^value)*0x100000001b3)&0xffffffffffffffff
        digest &= 0x0fffffffffffffff
        key=digest.to_bytes(8,"little")
        offsets=[i for i in range(32,len(data)-7) if data[i:i+8]==key]
        assert len(offsets)==1
        actual=unpack_from("<H",data,offsets[0]+8)[0]
        assert actual==parent and iri.encode("utf-8") in cbld
        entries.append({"iri":iri,"parent":actual,"descriptorOffset":offsets[0],"jointIdHex":f"{digest:016x}"})
    return {"copyright":RIGHTS,"license":LICENSE,"licenseIri":LICENSE_IRI,
            "container":pin(leaf),"version":version,"jointCount":count,"lexicalJoin":"CBLD IRI to native SKL2 joint ID",
            "pass":True,"descriptors":entries}

def components(path):
    points, faces, lo, hi = mesh_sections(path)
    world=[tuple(x+(y-x)*z/65535 for x,y,z in zip(lo,hi,p)) for p in points]
    connections=defaultdict(set)
    for i,j,k in faces:
        for a,b in ((i,j),(j,k),(k,i)):
            a,b=points[a],points[b]
            connections[a].add(b)
            connections[b].add(a)
    groups={}
    indexed=defaultdict(list)
    for v in connections:
        if v in groups:
            continue
        ident=len(indexed)
        pending=deque([v])
        groups[v]=ident
        while pending:
            p=pending.popleft()
            indexed[ident].append(p)
            for neighbor in connections[p]:
                if neighbor not in groups:
                    groups[neighbor]=ident
                    pending.append(neighbor)
    if not indexed:
        return []
    world_by_key=dict(zip(points,world))
    triangles=defaultdict(list)
    for face in faces:
        triangles[groups[points[face[0]]]].append(tuple(world[i] for i in face))
    rows=[]
    for key,vertices in indexed.items():
        cloud=[world_by_key[p] for p in vertices]
        triangles_here=triangles[key]
        volume=0
        for a,b,c in triangles_here:
            volume+=sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))/6
        rows.append((cloud,triangles_here,volume))
    return rows

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def nearest_row(registry,rows):
    x,z,_,_=registry
    return min(rows,key=lambda r:hypot(sum(p[0] for p in r[0])/len(r[0])-x/1000,
                                     sum(p[2] for p in r[0])/len(r[0])-z/1000))

def edge_min_norm(a,b):
    v=tuple(y-x for x,y in zip(a,b))
    length=dot(v,v)
    if not length:
        return hypot(*a)
    t=max(0,min(1,-dot(a,v)/length))
    return hypot(*(p+t*q for p,q in zip(a,v)))

def collar_clearance(key,row,ring):
    jaw,side,index=key
    x,z,ux,uz=tooth_frame(index,side,jaw)
    center_y=9.1 if index==0 else 10.6
    center=(x+side*(center_y-8)*.085,z-(center_y-8)*.045)
    scale=.79 if index==0 else 1.02
    def local(p):
        dx,dz=p[0]-center[0]/1000,p[2]-center[1]/1000
        return (side*ux*dx+uz*dz,(-side*uz*dx+ux*dz)/scale)
    lo,hi=min(p[1] for p in ring[0]),max(p[1] for p in ring[0])
    ring_floor=min(edge_min_norm(local(a),local(b)) for triangle in ring[1] for a,b in pairwise((*triangle,triangle[0])))
    root_points=[p for p in row[0] if lo<=p[1]<=hi]
    for triangle in row[1]:
        for a,b in pairwise((*triangle,triangle[0])):
            for y in (lo,hi):
                if (a[1]<y<b[1]) or (b[1]<y<a[1]):
                    f=(y-a[1])/(b[1]-a[1])
                    root_points.append(tuple(u+(v-u)*f for u,v in zip(a,b)))
    root_max=max(hypot(*local(p)) for p in root_points)
    # The minimum-inside section of the torus is the ring of smallest radii at
    # the projected row of native inner vertices. Its convex polygon lies inside
    # the actual collar opening at every height, so containment gives a bound.
    local_ring=[local(p) for p in ring[0]]
    inner_radius=min(hypot(*p) for p in local_ring)
    inner=sorted((p for p in local_ring if hypot(*p)<inner_radius+.000014),
                 key=lambda q:atan2(q[1],q[0]))
    gap=1.0
    for a,b in pairwise((*inner,inner[0])):
        dx,dz=b[0]-a[0],b[1]-a[1]
        denom=hypot(dx,dz)
        if denom<1e-10:
            continue
        gap=min(gap,min((dx*(p[1]-a[1])-dz*(p[0]-a[0]))/denom
                        for p in map(local,root_points)))
    return {"jaw":jaw,"side":side,"toothNumber":index+1,"collarCentreMm":[center[0],jaw*center_y,center[1]],
        "collarBoundsYM":[lo,hi],"minimumProjectedRingRadiusM":ring_floor,"maximumProjectedRootRadiusM":root_max,
        "nativeInnerPolygonVertices":len(inner),
        "conservativeClearanceMm":1000*gap*min(1,scale)}

def clearance_audit(path):
    geometry=components(path)
    solids=[r for r in geometry if r[2]>0 and len(r[0])>300 and len(r[0])!=498]
    rings=[r for r in geometry if r[2]>0 and len(r[0])==192]
    registry={(jaw,side,i):tooth_frame(i,side,jaw)
              for jaw in (1,-1) for side in (-1,1) for i in range(8)}
    rows={k:nearest_row(f,[r for r in solids if (sum(p[1] for p in r[0])>0)==(k[0]>0)]) for k,f in registry.items()}
    separations=[]
    for jaw in (1,-1):
        ordered=[(jaw,-1,i) for i in reversed(range(8))]+[(jaw,1,i) for i in range(8)]
        for left,right in pairwise(ordered):
            p,q=registry[left],registry[right]
            dx,dz=q[0]-p[0],q[1]-p[1]
            axis=(dx/hypot(dx,dz),0,dz/hypot(dx,dz))
            gap=min(dot(axis,v) for v in rows[right][0])-max(dot(axis,v) for v in rows[left][0])
            separations.append({"teeth":[left,right],"separatingAxis":axis,"projectionGapMm":gap*1000})
    collars=[]
    for key,frame in registry.items():
        if key[2] in (0,5):
            ring=nearest_row(frame,[r for r in rings if (sum(p[1] for p in r[0])>0)==(key[0]>0)])
            collars.append(collar_clearance(key,rows[key],ring))
    return {"copyright":RIGHTS,"license":LICENSE,"licenseIri":LICENSE_IRI,
        "source":pin(path),"adjacentToothProjection":separations,"rootToCollar":collars,
        "uniqueToothMatches":len(set(id(r) for r in rows.values())),"closedRingCount":len(rings),
        "minimumAdjacentToothProjectionMm":min(row["projectionGapMm"] for row in separations),
        "minimumRootToCollarClearanceMm":min(row["conservativeClearanceMm"] for row in collars)}

def same_registered_vertices(local, full):
    """Bound packed quantization differences against the full directly authored wall."""
    def vertices(path):
        encoded,_,lo,hi=mesh_sections(path)
        return [tuple(a+(b-a)*v/65535 for a,b,v in zip(lo,hi,p)) for p in encoded]
    bucket=defaultdict(list)
    quantum=.000002
    for p in vertices(full):
        bucket[tuple(round(v/quantum) for v in p)].append(p)
    local_pts=vertices(local)
    qdist=[]
    for p in local_pts:
        key=tuple(round(v/quantum) for v in p)
        candidates=(q for shift in product((-1,0,1),repeat=3)
            for q in bucket.get(tuple(a+b for a,b in zip(key,shift)),[]))
        distance=min((sqrt(sum((a-b)**2 for a,b in zip(p,q))) for q in candidates), default=None)
        qdist.append(distance)
    return {"local":pin(local),"registeredFullWall":pin(full),"localVertexCount":len(local_pts),
        "unmatchedWithinAdjacentBuckets":sum(q is None for q in qdist),
        "maximumNearestVertexDistanceM":max((q for q in qdist if q is not None),default=None),
        "method":"Native independently quantized vertex comparison in the same patient frame"}

def lumen_route_apex(path,index):
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))
    def cross(a,b):
        return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
    def ray_triangle(a,b,triangle):
        p0,p1,p2=triangle
        vector=sub(b,a)
        side1,side2=sub(p1,p0),sub(p2,p0)
        h=cross(vector,side2)
        det=dot(side1,h)
        if abs(det)<1e-16:
            return None
        q=sub(a,p0)
        u=dot(q,h)/det
        bary=cross(q,side1)
        v=dot(vector,bary)/det
        t=dot(side2,bary)/det
        return t if 0<=t<=1 and u>=0 and v>=0 and u+v<=1 else None
    x,z,_,_=tooth_frame(index,1,1)
    def point(y):
        return ((x+.085*max(0,y-8))/1000,y/1000,(z-.045*max(0,y-8))/1000)
    mesh=mesh_surface(path)
    trace=[point(y) for y in (5.2,8.0,16.5,18.8,19.15,19.32,20.0)]
    collisions=[]
    for i,(start,end) in enumerate(zip(trace,trace[1:])):
        collisions.append({"segment":i,"surfaceIntersections":sum(ray_triangle(start,end,t) is not None for t in mesh)})
    sections=[]
    for y in (.0052,.0093,.0160,.0188,.01915,.01921):
        row=cut_contours(mesh,(0,1,0,-y))
        for loop in row["cavities"]:
            loop["equivalentDiameterMm"]=2*sqrt(loop["areaMm2"]/pi)
        row["superiorCoordinateM"]=y
        sections.append(row)
    return {"continuousCentrelineM":trace,"triangleIntersectionTests":collisions,"apicalApproachContours":sections,
            "centrelineReachesBeyondApexWithoutWallIntersection":all(not r["surfaceIntersections"] for r in collisions)}

def list_hmc_members(path):
    def read_cbor(stream):
        first=stream.read(1)[0]
        kind,arg=first>>5,first&31
        if arg>=24 and kind!=7:
            arg=int.from_bytes(stream.read(1<<(arg-24)),"big")
        if kind==0:
            return arg
        if kind==2:
            return stream.read(arg)
        if kind==3:
            return stream.read(arg).decode("utf-8")
        if kind==4:
            return [read_cbor(stream) for _ in range(arg)]
        if kind==5:
            return {read_cbor(stream):read_cbor(stream) for _ in range(arg)}
        if kind==7:
            return {20:False,21:True,22:None}[arg]
        raise ValueError(f"Unexpected HMC index type {kind:#x}")
    data=path.read_bytes()
    version,flags,count,start,size,total=unpack_from("<HHIQQQ",data,4)
    assert data[:4]==b"QBDL" and version==1 and total==len(data) and start+size==total
    stream=io.BytesIO(data[start:])
    rows=read_cbor(stream)
    assert len(rows)==count==len({row["key"] for row in rows}) and stream.tell()==size
    return {row["key"]:row for row in rows},data,start,flags

def verify_hmc_members(bundle, paths):
    rows,data,start,flags=list_hmc_members(bundle)
    receipts=[]
    for key,path in paths.items():
        row=rows[f"outputs/{key}"]
        off,num=row["offset"],row["length"]
        assert 64<=off<=start-num and off%(4096 if flags&1 else 64)==0
        digest=sha256(data[off:off+num]).hexdigest()
        assert num==path.stat().st_size and digest==bytes(row["sha256"]).hex()==sha(path), key
        receipts.append({"key":f"outputs/{key}","source":pin(path),"offset":off,"length":num,"sha256":digest})
    return receipts

def section_bytes(path, want):
    data = path.read_bytes()
    table,count = unpack_from("<II",data,56)
    for i in range(count):
        row = table+24*i
        if data[row]==want:
            pos,size=unpack_from("<II",data,row+4)
            return data[pos:pos+size]
    raise ValueError(f"Missing 10D section {want}")


def seal_invoke(name, lumen_iri):
    refinement=os.environ.get("DENTAL_REFINE_BOX")
    refine=f", refinement_bounds: {refinement}" if refinement else ""
    return f"""let {name} = capability.invoke("hypermedia.manifold.seal_sdf_brick_10d", {{
      mesh: wall_mesh, entity_iri: "{ASSET_IRI}", wall_iri: "{WALL}", lumen_iri: "{lumen_iri}",
      resolution: 64, padding: 0.0015, narrow_band_voxels: 4.0{refine}
    }});"""

def rig_invoke():
    names=("maxillomandibular-occlusal-root",*(iri.split("#")[-1] for iri in CAVITIES),
           "maxillary-arch","mandibular-arch","periodontal-ligament-collar")
    joints=[]
    for index,name in enumerate(names):
        parent="parent: 0," if index else ""
        limits="[0.06,0.03,-0.38,0.06]" if name=="mandibular-arch" else "[0,0,0,0]"
        joints.append(f'{{iri:"{ASSET_IRI}#{name}",{parent} swing_twist_rad:{limits}, solver_regime:0, '
                      f'cortical_bmd_mg_cm3:0, trabecular_bv_tv:0, bone_length_m:0.01, '
                      f'segment_mass_kg:0.001, epistemic_tier:6, observation_method:0, confidence_q8:170, '
                      f'flags:0, provenance_assertion_idx:0}}')
    return 'let rigged = capability.invoke("hypermedia.kinetics.compile_skl2_rig", {source: sealed.asset, joints: ['+', '.join(joints)+']});'

def overlay_vibe(index):
    rows=[sculpt_vibe()]
    if index is None:
        entries={}
        for name,mesh in (("anatomy","wall_mesh"),("pulp-cast","pulp_cast_assembly.mesh"),("tooth-root-collar-dissection","exposure.mesh")):
            var=name.replace("-","_")
            rows.append(compile_mesh(var,mesh,name))
            entries[f"{name}.10d"]=var
    else:
        rows.append(seal_invoke("sealed",CAVITIES[index]))
        stem=SLUG if index==0 else "whole-arch-radicular-field"
        entries={f"{stem}.10d":"sealed.asset",f"{stem}.sdfb":"sealed.field"}
        if index==0:
            rows.append(rig_invoke())
            entries[f"{stem}.10d"]="rigged.container_10d"
            entries["whole-arch-pre-rig.10d"]="sealed.asset"
    return file_bank(rows,entries)

def initial_pass(mode):
    folder=package_dir()/mode
    if mode=="identify":
        return native(folder,["find","sdf"],folder/"catalog.log")
    if mode=="geometry":
        export=run_native_source(folder,overlay_vibe(None))
        for key in ("anatomy","pulp-cast","tooth-root-collar-dissection"):
            native(folder,["preview","--asset",export/f"{key}.10d","--out",folder/(key+"-views")],folder/(key+"-preview.log"))
    else:
        export=run_native_source(folder,overlay_vibe(0 if mode=="primary" else 1))
    return export



def rdf_header():
    return HEADER + f"""@prefix a: <{NS}> .
@prefix dct: <http://purl.org/dc/terms/> .
@prefix fma: <http://purl.org/sig/ont/fma/> .
@prefix skos: <http://www.w3.org/2004/02/skos/core#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
"""


def overlay_shex():
    return HEADER+f"""PREFIX a: <{NS}>
PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>
<Dentition> {{ a:lumenCavity IRI {{2}} ; a:wallSurface IRI }}
<Tooth> {{ a:partOf IRI ; a:toothPosition xsd:integer ; a:laterality xsd:string }}
<Section> {{ a:sectionKey xsd:string ; a:sectionLumen IRI }}
"""


def overlay_rules():
    return rdf_header()+"""{ ?part a:partOf ?parent . ?parent a:partOf ?arch . }
=> { ?part a:partOf ?arch . } .
{ ?chamber a:continuousWith ?canal . } => { ?canal a:continuousWith ?chamber . } .
"""


def overlay_authorship():
    return rdf_header()+f'<{ASSET_IRI}> dct:creator "Timothy Charles Holborn" ; dct:rights "{RIGHTS}" ; dct:license <{LICENSE_IRI}> .\n'


def reopen_overlay():
    heartbeat()
    folder = package_dir()
    hmc = folder / f"{SLUG}.hmc"
    strict = folder / "strict" / f"{SLUG}.hmc"
    export = folder / "strict" / "export"
    present = folder / "strict" / f"{SLUG}.html"
    strict.parent.mkdir(exist_ok=True)
    if not strict.exists():
        if export.exists() or present.exists():
            raise SystemExit(f"create-only refuse {strict} or {export} or {present}")
        native(
            folder,
            ["produce", "--reopen", hmc, "--out", strict, "--export-dir", export, "--present", present],
            folder / f"{RUN}-reopen.log",
            timeout=1800,
            gpu=True,
        )
    return sha(hmc) == sha(strict), strict


def preview_overlay():
    heartbeat()
    folder = package_dir()
    out = folder / "preview"
    leaf = folder / "export" / f"{SLUG}.10d"
    if out.exists():
        return out
    native(
        folder,
        [
            "preview",
            "--asset",
            leaf,
            "--out",
            out,
            "--hmc",
            folder / f"{SLUG}.hmc",
            "--asset-key",
            f"outputs/{SLUG}.10d",
        ],
        folder / f"{RUN}-preview.log",
        timeout=900,
        gpu=True,
    )
    return out


def verify_overlay():
    folder = package_dir()
    log = folder / f"{RUN}-verify.log"
    native(folder, ["verify-outputs", folder / "export"], log, timeout=180, check=False)
    return log


def validate_overlay(leaf):
    folder=package_dir()
    _,_,lo,hi=mesh_sections(leaf)
    modeled={
        "height_or_length_m":(hi[2]-lo[2],"Derived"),
        "body_mass_kg":(None,"Unknown"),
        "cortical_bmd_g_cm3":(None,"Unknown"),
        "kinematic_solver_regime":("Static SKL2 occlusal and gomphosis registration","ModelAssumption"),
        "joint_swing_twist_limits":([0,0,0,0],"ModelAssumption"),
        "musculotendon_actuation_pathways":(None,"Unknown"),
        "multiscale_strata_l0_l6":(["L0","L1","L2","L3","L4","L5","L6QuantumPhysics"],"Derived"),
        "registered_permanent_tooth_count":(32,"ModelAssumption"),
        "donor_controls":(None,"Unknown"),
    }
    ledger={"copyright":RIGHTS,"license":LICENSE,"licenseIri":LICENSE_IRI,"source":pin(leaf),
            "subject_class":"HumanAnatomy","fields":[{"name":key,"value":value,"claim_basis":basis}
            for key,(value,basis) in modeled.items()]}
    write_json(folder/"model-parameter-ledger.json",ledger)
    args={"subject_class":"HumanAnatomy","asset_10d_path":str(leaf),"fields":ledger["fields"],
          "data_ttl":(folder/"element.n3").read_text(encoding="utf-8"),
          "shapes_ttl":(folder/"element.shacl.ttl").read_text(encoding="utf-8")}
    messages=[
        {"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26",
         "capabilities":{},"clientInfo":{"name":PRODUCER,"version":"1"}}},
        {"jsonrpc":"2.0","method":"notifications/initialized"},
        {"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"synth_validate_model","arguments":args}},
    ]
    env=dict(os.environ,SYNTH_INPUT_ROOT=r"C:\github",SYNTH_OUTPUT_ROOT=str(HERE))
    pin(SYNTH,SYNTH_SHA)
    result=subprocess.run([str(SYNTH),"mcp"],cwd=folder,env=env,
        input="\n".join(map(json.dumps,messages))+"\n",capture_output=True,encoding="utf-8",timeout=180,check=True)
    response=next(row for row in map(json.loads,result.stdout.splitlines()) if row.get("id")==2)
    log=folder/"native-model-validation.json"
    write_json(log,{"copyright":RIGHTS,"license":LICENSE,"licenseIri":LICENSE_IRI,"response":response})
    return log


def overlay_n3(sections, scope, open_scope):
    rows = [rdf_header(),
        f'<{ASSET_IRI}> a a:AdultDentalArches ; a:atlasJob "{JOB}" ; '
        f'a:coordinateFrame "patient left, superior, anterior, metres" ; '
        f'a:wallSurface <{WALL}> ; '
        f'dct:creator "Timothy Charles Holborn" ; dct:rights "{RIGHTS}" ; dct:license <{LICENSE_IRI}> ; rdfs:label "{TITLE}" .',
        f'<{ASSET_IRI}> a:lumenCavity <{CAVITIES[0]}> .',
        f'<{ASSET_IRI}> a:lumenCavity <{CAVITIES[1]}> .',
        f'<{ASSET_IRI}> a:coronalPulpChamber <{CAVITIES[0]}> .',
        f'<{ASSET_IRI}> a:radicularRootCanal <{CAVITIES[1]}> .',
        f'<{WALL}> a a:DentalAndAlveolarWall ; a:partOf <{ASSET_IRI}> .',
        f'<{ASSET_IRI}#maxillomandibular-occlusal-root> a a:OcclusalFrame ; a:partOf <{ASSET_IRI}> .',
        f'<{CAVITIES[0]}> a a:CoronalPulpSpace ; a:partOf <{ASSET_IRI}> ; '
        f'a:continuousWith <{CAVITIES[1]}> ; a:memberKey "outputs/{SLUG}.10d" .',
        f'<{CAVITIES[1]}> a a:RadicularPulpSpace ; a:partOf <{ASSET_IRI}> ; '
        f'a:memberKey "outputs/whole-arch-radicular-field.10d" .',
        f'<{ASSET_IRI}#periodontal-ligament-collar> a a:GomphosisCollar ; a:partOf <{ASSET_IRI}> ; '
        f'a:uberonClass <http://purl.obolibrary.org/obo/UBERON_0008266> .',
    ]
    for jaw in ("maxillary","mandibular"):
        rows.append(f'<{ASSET_IRI}#{jaw}-arch> a a:DentalArch ; a:partOf <{WALL}> ; a:modeledToothCount 16 .')
        for side in ("left","right"):
            for index in range(8):
                rows.append(f'<{ASSET_IRI}#{jaw}-{side}-tooth-{index+1}> a a:PermanentTooth ; '
                            f'a:partOf <{ASSET_IRI}#{jaw}-arch> ; a:toothPosition {index+1} ; '
                            f'a:laterality "{side}" ; skos:broadMatch <{ASSET_IRI}#{jaw}-tooth> .')
    for key,fma,_,uberon,_ in REFERENCES:
        rows.append(f'<{ASSET_IRI}#{key}> a:fmaClass <http://purl.org/sig/ont/fma/fma{fma}> ; '
                    f'a:uberonClass <http://purl.obolibrary.org/obo/UBERON_{uberon}> .')
    for iri,label in zip(CAVITIES,CAVITY_LABELS):
        rows.append(f'<{iri}> rdfs:label "{label}" .')
    rows.append(f'<{ASSET_IRI}> a:reviewedScope {json.dumps(scope)} ; a:openScope {json.dumps(open_scope)} .')
    for item in sections:
        name, plane = item["key"], item["plane"]
        subject = f"<{ASSET_IRI}#section-{name}>"
        rows.append(f'{subject} a a:NamedSection ; a:partOf <{ASSET_IRI}> ; '
                    f'a:sectionKey {json.dumps(name)} ; a:rosterSection {json.dumps(item["roster"])} ; '
                    f'a:displayLabel {json.dumps(item["label"])} ; a:plane "{",".join(map(fmt,plane))}" ; '
                    f'a:sectionLumen <{CAVITIES[item["target"]]}> ; '
                    f'a:sourceLeafSha256 "{item["leaf"]["sha256"]}" ; a:sourceFieldSha256 "{item["field"]["sha256"]}" ; '
                    f'a:lumenTriangleCount {item["nativeLumenTriangles"]} ; a:genuineLumenTriangleCount {item["genuineLumenTriangles"]} .')
        for site in item["sites"]:
            rows.append(f'{subject} a:sectionTooth <{site["toothIri"]}> .')
    for name,plane in CARDINAL_CONTROLS.items():
        rows.append(f'<{ASSET_IRI}#control-{name}> a a:CardinalMorphologyControl ; a:partOf <{ASSET_IRI}> ; '
                    f'a:rosterSection "{name}" ; a:plane "{",".join(map(fmt,plane))}" ; a:memberKey "outputs/section-controls/{name}.10d" .')
    for url,year,description in SOURCES:
        rows.append(f'<{ASSET_IRI}> dct:source <{url}> . <{url}> dct:date "{year}" ; dct:description "{description}" .')
    return "\n".join(rows)+"\n"

def overlay_shacl():
    return rdf_header()+"""@prefix sh: <http://www.w3.org/ns/shacl#> .
a:DentitionShape a sh:NodeShape ; sh:targetClass a:AdultDentalArches ;
  sh:property a:CoronalPartShape, a:RadicularPartShape, a:RightsShape, a:CreatorShape, a:LicenseShape .
a:CoronalPartShape sh:path a:coronalPulpChamber ; sh:minCount 1 ; sh:maxCount 1 ; sh:nodeKind sh:IRI .
a:RadicularPartShape sh:path a:radicularRootCanal ; sh:minCount 1 ; sh:maxCount 1 ; sh:nodeKind sh:IRI .
a:RightsShape sh:path dct:rights ; sh:minCount 1 ; sh:maxCount 1 .
a:CreatorShape sh:path dct:creator ; sh:minCount 1 ; sh:maxCount 1 .
a:LicenseShape sh:path dct:license ; sh:minCount 1 ; sh:maxCount 1 ; sh:nodeKind sh:IRI .
a:SectionShape a sh:NodeShape ; sh:targetClass a:NamedSection ;
  sh:property a:SectionLumenShape, a:LeafDigestShape, a:FieldDigestShape .
a:SectionLumenShape sh:path a:sectionLumen ; sh:minCount 1 ; sh:maxCount 1 ; sh:nodeKind sh:IRI .
a:LeafDigestShape sh:path a:sourceLeafSha256 ; sh:minCount 1 ; sh:maxCount 1 .
a:FieldDigestShape sh:path a:sourceFieldSha256 ; sh:minCount 1 ; sh:maxCount 1 .
"""


def licensed(**doc):
    return {"copyright":RIGHTS, "license":LICENSE, "licenseIri":LICENSE_IRI, **doc}


def fields(candidate):
    full = HERE/candidate
    return tuple((full/stage/"export"/f"{stem}.10d", full/stage/"export"/f"{stem}.sdfb")
                 for stage,stem in (("primary",SLUG),("radicular","whole-arch-radicular-field")))


def verify_pair(candidate):
    (primary,pf),(alternate,af)=fields(candidate)
    a,b=pf.read_bytes(),af.read_bytes()
    assert a[:52]==b[:52] and a[56:64]==b[56:64] and len(a)==len(b)
    assert a!=b and (len(a)-64)%1152==0
    for off in range(64,len(a),1152):
        assert a[off:off+16]==b[off:off+16] and a[off+32:off+1152]==b[off+32:off+1152]
    mesh=section_bytes(primary,1)
    assert mesh==section_bytes(alternate,1)
    assert section_bytes(primary,0x18)==a and section_bytes(alternate,0x18)==b
    assert verify_skl2_cavity_children(primary)
    return licensed(meshSha256=sha256(mesh).hexdigest(), sameMesh=True, sameSamples=True,
                    sameOccupancy=True, records=(len(a)-64)//1152,
                    sources=[{"leaf":pin(leaf),"field":pin(field)} for leaf,field in fields(candidate)])


def emit_cuts(folder, specs, candidate, controls=False):
    rows=[HEADER.replace("# ","// "), 'requires [capability("capability.invoke")];']
    entries={}
    for i,(key,plane,target) in enumerate(specs):
        rows.append(f'let cut_{i} = capability.invoke("hypermedia.manifold.configure_interactive_cutaway", '
                    f'{{source: "field-{target}", plane_abcd: [{",".join(map(fmt,plane))}]}});')
        entries[f"sections/{key}.json"]=f"cut_{i}.descriptor"
    if controls:
        for i,(key,plane) in enumerate(CARDINAL_CONTROLS.items()):
            rows.append(f'let control_{i} = capability.invoke("hypermedia.manifold.configure_interactive_cutaway", '
                        f'{{source: "field-{i}", plane_abcd: [{",".join(map(fmt,plane))}]}});')
            entries[f"section-controls/{key}.json"]=f"control_{i}.descriptor"
    path=folder/"source.vibe"
    write_text(path,file_bank(rows,entries))
    preflight(path.read_text(encoding="utf-8"))
    args=["produce","--profile","files","--quality-profile","production16","--source",path,
          "--out",folder/"cutaways.hmc","--export-dir",folder/"export"]
    for i,(leaf,_) in enumerate(fields(candidate)):
        args.extend(("--input",f"field-{i}","10d",leaf))
    native(folder,args,folder/"produce.log")
    return sorted((folder/"export"/key for key in entries))


def semantics(folder, candidate, section_report):
    sections=section_report["sections"]
    scope=section_report["scope"]
    open_scope=section_report["openScope"]
    docs={"element.n3":overlay_n3(sections,scope,open_scope),
          "element.shacl.ttl":overlay_shacl(),"element.shex":overlay_shex(),
          "partonomy-rules.n3":overlay_rules(),"rights/authorship.n3":overlay_authorship(),
          "species.md":HEADER+"\n# Adult permanent dental arches\n\n"+scope+"\n\n"+open_scope+"\n"}
    for key,value in docs.items():
        write_text(folder/key,value)
    manifest={"schema":"yaml-ld-q42/v2","assetId":ASSET_IRI,"asset_id":ASSET_IRI,"jobId":JOB,
              "type":"AdultDentalArches","qualityProfile":"production16","scope":scope,"openScope":open_scope,
              "frame":{"unit":"metre","axes":["patient left","superior","anterior"]},
              "rights":{"creator":"Timothy Charles Holborn","copyright":RIGHTS,"license":LICENSE,"licenseIri":LICENSE_IRI},
              "asset":{"geometry":f"{SLUG}.10d","field":f"{SLUG}.sdfb","semantics":"semantics/element.q42"},
              "hmc":{"geometry":f"outputs/{SLUG}.10d","field":f"outputs/{SLUG}.sdfb",
                     "alternateGeometry":"outputs/retained/whole-arch-radicular-field.10d",
                     "alternateField":"outputs/retained/whole-arch-radicular-field.sdfb",
                     "semanticVault":f"outputs/semantics/{SLUG}.q42","sections":"outputs/sections",
                     "cardinalControls":"outputs/section-controls"},
              "sections":sections,"cardinalMorphologyControls":section_report.get("exactControls",[]),
              "strata":{"L0":"Native signed tissue field and dental pulp sections",
                        "L1":"Occlusal SKL2 registration and periodontal gomphosis",
                        "L2":"Periodontal collars represented by static reference geometry",
                        "L3":"No molecular model",
                        "L4":"Permanent tooth crowns, tapered root canals and pulp chamber tissue",
                        "L5":"Outside dental atlas scope","L6":"L6QuantumPhysics",
                        "L6QuantumPhysics":"Outside dental atlas scope"}}
    write_text(folder/"manifest.q42.yaml",HEADER+json.dumps(manifest,indent=2)+"\n")
    query=f"""SELECT ?creator ?rights ?license WHERE {{
      <{ASSET_IRI}> <http://purl.org/dc/terms/creator> ?creator .
      <{ASSET_IRI}> <http://purl.org/dc/terms/rights> ?rights .
      <{ASSET_IRI}> <http://purl.org/dc/terms/license> ?license .
    }}"""
    picks_query=f"""SELECT ?section ?key ?lumen ?leaf ?field ?count WHERE {{
      ?section <{NS}sectionKey> ?key .
      ?section <{NS}sectionLumen> ?lumen .
      ?section <{NS}sourceLeafSha256> ?leaf .
      ?section <{NS}sourceFieldSha256> ?field .
      ?section <{NS}genuineLumenTriangleCount> ?count .
    }}"""
    labels_query="SELECT ?subject ?label WHERE { ?subject <http://www.w3.org/2000/01/rdf-schema#label> ?label . }"
    records=[]
    for stem in ("element",SLUG):
        vault=folder/f"{stem}.q42"
        if not vault.exists():
            native(folder,["compile","--source",folder/"element.n3","--out",vault,"--format","n3"],
                   folder/f"{stem}-compile.log")
        rights=sparql_read(folder,vault,query)
        assert len(rights)==1 and rights[0]["?creator"]=="Timothy Charles Holborn" and rights[0]["?rights"]==RIGHTS
        assert rights[0]["?license"].strip("<>")==LICENSE_IRI
        picks=sparql_read(folder,vault,picks_query)
        actual=sorted((r["?key"],r["?lumen"].strip("<>"),r["?leaf"],r["?field"],int(r["?count"].split("^^")[0])) for r in picks)
        expect=sorted((r["key"],CAVITIES[r["target"]],r["leaf"]["sha256"],r["field"]["sha256"],r["genuineLumenTriangles"]) for r in sections)
        assert actual==expect,(actual,expect)
        labels=sparql_read(folder,vault,labels_query)
        assert {(r["?subject"].strip("<>"),r["?label"]) for r in labels}=={(ASSET_IRI,TITLE),*zip(CAVITIES,CAVITY_LABELS)},labels
        records.append({"vault":pin(vault),"rights":rights,"labels":labels,"sections":picks,"triples":sparql_read(folder,vault,"SELECT ?s ?p ?o WHERE { ?s ?p ?o }")})
    norm=lambda rows: sorted(json.dumps(row,sort_keys=True) for row in rows)
    assert norm(records[0]["triples"])==norm(records[1]["triples"])
    write_json(folder/"semantic-parity.json",licensed(assets=records,rightsQuery=query,sectionQuery=picks_query,labelsQuery=labels_query))


def pack(candidate, cuts, report_file):
    folder=package_dir()
    section_report=json.loads(report_file.read_text(encoding="utf-8"))
    semantics(folder,candidate,section_report)
    (primary,pf),(alternate,af)=fields(candidate)
    source=HERE/candidate
    bindings={key:(kind,folder/name) for name,kind,key in OVERLAY_INPUTS if key!="authoring/source.vibe"}
    bindings.update({
        f"{SLUG}.10d":("10d",primary), f"{SLUG}.sdfb":("sdfb",pf),
        "retained/whole-arch-radicular-field.10d":("10d",alternate),
        "retained/whole-arch-radicular-field.sdfb":("sdfb",af),
        "authoring/source.vibe":("vibe",source/"primary"/"source.vibe"),
        "authoring/radicular.vibe":("vibe",source/"radicular"/"source.vibe"),
        "authoring/cutaways.vibe":("vibe",cuts/"source.vibe"),
        "support/section-audit.json":("json",report_file),
        "support/semantic-parity.json":("json",folder/"semantic-parity.json"),
    })
    geometry_source = HERE/section_report.get("geometryCandidate",candidate)/"geometry"
    for key in ("pulp-cast","tooth-root-collar-dissection"):
        bindings[f"supplement/{key}.10d"]=("10d",geometry_source/"export"/f"{key}.10d")
    for key,path in (("registered-clearance",geometry_source),("topology",geometry_source),
                     ("registered-apical-approach",geometry_source),
                     ("paired-fields",source),("signed-route-audit",source),("mesh-registered-signed-paths",source),("native-identity-and-registration",source)):
        receipt=path/f"{key}.json"
        if receipt.is_file():
            bindings[f"support/{key}.json"]=("json",receipt)
    for control in section_report.get("exactControls",[]):
        leaf=Path(control["controlLeaf"]["path"])
        bindings[control["memberKey"].removeprefix("outputs/")]=("10d",leaf)
    morphology_source=source/"morphology-controls"/"source.vibe"
    bindings["authoring/morphology-controls.vibe"]=("vibe",morphology_source)
    selected_keys={a["key"] for a in section_report["sections"]}
    for cut in sorted((cuts/"export").rglob("*.json")):
        key=cut.relative_to(cuts/"export").as_posix()
        if key.startswith("sections/") and cut.stem in selected_keys:
            bindings[key]=("json",cut)
    hmc=folder/f"{SLUG}.hmc"
    src=folder/"repack.vibe"
    rows=[f'{{key: "{key}", kind: "{kind}", input: "b{i}"}}' for i,(key,(kind,_)) in enumerate(bindings.items())]
    write_text(src,HEADER.replace("# ","// ")+"let mut asset = {files: [\n"+",\n".join(rows)+"\n]};\n")
    args=["produce","--profile","files","--quality-profile","production16","--source",src,
          "--out",hmc,"--export-dir",folder/"export","--present",folder/f"{SLUG}.html"]
    for i,(kind,source_path) in enumerate(bindings.values()):
        args.extend(("--input",f"b{i}",kind,source_path))
    native(folder,args,folder/"repack.log")
    members=verify_hmc_members(hmc,{key:path for key,(_,path) in bindings.items()})
    write_json(folder/"physical-hmc-members.json",licensed(bundle=pin(hmc),members=members))
    leaf=folder/"export"/f"{SLUG}.10d"
    assert sha(leaf)==sha(primary)
    strict_ok,strict_path=reopen_overlay()
    assert strict_ok,(sha(hmc),sha(strict_path))
    preview_overlay()
    verify_overlay()
    validate_overlay(leaf)





def finalize(candidate, cuts, report_file):
    folder=package_dir()
    report=json.loads(report_file.read_text(encoding="utf-8"))
    for i in (0,1):
        assert any(row["genuineLumenTriangles"]>=450 and row["target"]==i for row in report["sections"])
    native_model=json.loads((folder/"native-model-validation.json").read_text(encoding="utf-8"))
    data=native_model["response"]["result"]["structuredContent"]
    assert data["status"]=="pass" and data["populated_required"]==data["total_required"]==7
    assert data["shacl_extension_validation"]["conforms"] is True
    frame=folder/"export"
    leaf,field,bundle=frame/f"{SLUG}.10d",frame/f"{SLUG}.sdfb",folder/f"{SLUG}.hmc"
    strict=folder/"strict"/f"{SLUG}.hmc"
    assert sha(bundle)==sha(strict)
    view_names={"front":"front","side":"side","threeQuarter":"three-quarter"}
    views={label:pin(folder/"preview"/f"{name}-view-assumed.png") for label,name in view_names.items()}
    files={"leaf":pin(leaf),"field":pin(field),"bundle":pin(bundle),
           "elementVault":pin(frame/"semantics"/"element.q42"),
           "structureVault":pin(frame/"semantics"/f"{SLUG}.q42")}
    sources=HERE/candidate
    geometry=HERE/report.get("geometryCandidate",candidate)/"geometry"
    evidence_paths=[report_file,folder/"physical-hmc-members.json",folder/"semantic-parity.json",
                    folder/"native-model-validation.json",folder/"model-parameter-ledger.json",folder/"producer-visual-review.json",
                    sources/"paired-fields.json",sources/"signed-route-audit.json",sources/"mesh-registered-signed-paths.json",
                    geometry/"registered-clearance.json",geometry/"topology.json"]
    if (geometry/"registered-apical-approach.json").is_file():
        evidence_paths.append(geometry/"registered-apical-approach.json")
    evidence_paths.extend(path for path in sorted((cuts/"export").rglob("*.json"))
                          if path.parent.name=="sections" and any(row["key"]==path.stem for row in report["sections"]))
    for control in report.get("exactControls",[]):
        evidence_paths.append(Path(control["controlLeaf"]["path"]))
        evidence_paths.extend(Path(view["path"]) for view in control["views"].values())
    evidence_paths.append(sources/"morphology-controls"/"source.vibe")
    evidence_paths.extend([HERE/"native-a"/"identify"/"ontology-readback.json",
                           HERE/"native-c"/"refinement-limit.json",sources/"native-identity-and-registration.json"])
    verify_log=folder/f"{RUN}-verify.log"
    assert json.loads(verify_log.read_text(encoding="utf-8"))["overall_technical_status"]=="pass"
    evidence_paths.append(verify_log)
    assert all(path.is_file() for path in evidence_paths),evidence_paths
    attributes={"job":JOB,"assetId":ASSET_IRI,"producer":PRODUCER,"scope":report["scope"],
                "openScope":report["openScope"],"mode":"repaired","packageRoot":HERE.as_posix()}
    selection=HERE/"selection.json"
    write_json(selection,licensed(**attributes,files=files,strictHmc=pin(strict),
                                  threeViews=views,reviewEvidence=[pin(path) for path in evidence_paths]))
    paths={selection,report_file,HERE/"author.py",HERE/"audit.py",HERE/"neutral_controls.py",strict,bundle,*evidence_paths}
    for stage in (frame,folder/"preview",geometry/"pulp-cast-views",geometry/"tooth-root-collar-dissection-views"):
        paths.update(path for path in stage.rglob("*") if path.is_file())
    paths.update(path for path in folder.iterdir() if path.is_file() and path.name!="heartbeat.txt" and path.suffix!=".lock")
    paths.update(path for pair in fields(candidate) for path in pair)
    paths.update({geometry/"export"/"anatomy.10d",cuts/"source.vibe",sources/"primary"/"source.vibe",sources/"radicular"/"source.vibe"})
    handoff=HERE/"producer-handoff.json"
    write_json(handoff,licensed(**attributes,title=TITLE,
                                selectionSha256=sha(selection),artifactCount=len(paths),
                                nativeSealer=pin(SYNTH,SYNTH_SHA),sections=report["sections"],
                                artifacts=[{"path":path.as_posix(),"sha256":sha(path)} for path in sorted(paths)]))
    assert handoff.stat().st_size>2000
    for row in json.loads(handoff.read_text(encoding="utf-8"))["artifacts"]:
        assert row["sha256"]==sha(row["path"])
    print(sha(handoff))


if __name__=="__main__":
    cmd,*args=sys.argv[1:]
    if cmd in {"primary","radicular","geometry","identify"}:
        initial_pass(cmd)
    elif cmd=="pack":
        name,cut,report=args
        pack(name,HERE/cut,HERE/report)
    elif cmd=="finalize":
        name,cut,report=args
        finalize(name,HERE/cut,HERE/report)
    else:
        raise ValueError(cmd)
