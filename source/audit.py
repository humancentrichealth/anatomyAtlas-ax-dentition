# Copyright (c) 2026 Timothy Charles Holborn
# CC BY-NC-ND 4.0 https://creativecommons.org/licenses/by-nc-nd/4.0/
"""Reconstruct effective signed D14 routes and native cut cap topology."""

import array, ast, collections, json, os, pathlib, struct
from itertools import product
P=pathlib.Path
def crc32c(payload):
    tab=[]
    for value in range(256):
        for _ in range(8): value=(value>>1)^((value&1)*0x82F63B78)
        tab.append(value)
    crc=0xffffffff
    for value in payload: crc=(crc>>8)^tab[(crc^value)&255]
    return crc^0xffffffff
src=P("C:/github/anatomy/working/medical-atlas/production-wave-10/organs/verify_sdfb_organs.py")
ns={"struct":struct,"array":array.array,"Counter":collections.Counter,"crc32c":crc32c}
funcs=["read_lattice","distance"]
tree=ast.parse(src.read_text())
exec(compile(ast.Module(body=[node for node in tree.body if isinstance(node,ast.FunctionDef) and node.name in funcs], type_ignores=[]),str(src),"exec"),ns)
def component_labels(lattice,roi):
    n,lo,hi,vals=lattice
    pitch=tuple((b-a)/(n-1) for a,b in zip(lo,hi))
    low,high=roi or (lo,hi)
    active=[range(max(0,round((a-o)/p)),min(n,round((b-o)/p)+1)) for o,a,b,p in zip(lo,low,high,pitch)]
    def label_nodes():
        lr=array.array("i",[0])*len(vals)
        for z,y,x in product(*reversed(active)):
            idx=(z*n+y)*n+x
            if vals[idx]>0: lr[idx]=-1
        return lr
    labels=label_nodes()
    directions=[(dx,dy,dz) for dx,dy,dz in product((0,1),repeat=3) if dx or dy or dz]
    components=[]
    for i,label in enumerate(labels):
        if label!=-1: continue
        ident=len(components)+1
        labels[i]=ident
        q=collections.deque([i])
        c=0; nbound=0
        while q:
            j=q.popleft()
            c+=1
            z,r=divmod(j,n*n);y,x=divmod(r,n)
            nbound+=bool(x in (0,n-1) or y in (0,n-1) or z in (0,n-1))
            for sign in (-1,1):
                for dx,dy,dz in directions:
                    a,b,d=x+sign*dx,y+sign*dy,z+sign*dz
                    if 0<=a<n and 0<=b<n and 0<=d<n:
                        k=(d*n+b)*n+a
                        if labels[k]==-1:
                            labels[k]=ident
                            q.append(k)
        components.append((c,nbound))
    return labels,components,pitch
def grid_report(blob,seeds,roi):
    lattice,levels,ids=ns["read_lattice"](blob)
    n,lo,hi,vals=lattice
    labs,counts,pitch=component_labels(lattice,roi)
    results={}
    for key,point in seeds.items():
        x,y,z=(round((q-a)/p) for q,a,p in zip(point,lo,pitch))
        idx=(z*n+y)*n+x
        if all(0<=a<n for a in (x,y,z)):
            results[key]={"pointM":point,"indices":[x,y,z],"distanceM":vals[idx],"interpolatedDistanceM":ns["distance"](lattice,point),"component":labs[idx]}
    return dict(grid=n,pitchMm=[round(p*1000,6) for p in pitch],bricks=dict(levels),semanticIds=[f"{i:016x}" for i in ids],
                componentSizes=counts,positivitySeeds=results,roi=roi)
def audit(file,seeds,roi=None):
    blob=file.read_bytes()
    report={"effective":grid_report(blob,seeds,roi)}
    if len(report["effective"]["bricks"])>1:
        rows=[blob[i:i+1152] for i in range(64,len(blob),1152) if blob[i+12]==0]
        base=bytearray(blob[:64]+b"".join(rows))
        struct.pack_into("<I",base,8,len(rows));struct.pack_into("<I",base,52,crc32c(base[64:]))
        report["base"]=grid_report(base,seeds,roi)
    return report


import itertools, math, struct
CORNERS=((0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,0,1),(1,0,1),(1,1,1),(0,1,1))
TETS=((0,1,2,6),(0,2,3,6),(0,3,7,6),(0,7,4,6),(0,4,5,6),(0,5,1,6))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def interp(a,b,t):return tuple(x+t*(y-x) for x,y in zip(a,b))
def f32(a):return struct.unpack("<f",struct.pack("<f",a))[0]
def aperture_report(lattice,plane):
    size,origin,hi,dist=lattice
    roots=[]; owns=[]; cut=[]; touched=set(); keys={}
    n=plane[:3]
    slope=[(hi[i]-origin[i])/(size-1) for i in range(3)]
    basis=(1,0,0) if abs(n[0])<.8 else (0,1,0)
    tan=cross(basis,n); bit=cross(n,tan)
    epsilon=min(slope)*1e-8
    pivot=max(range(3),key=lambda k:(abs(n[k]),k))
    u=(pivot+1)%3; v=(pivot+2)%3
    def index(q):return (q[2]*size+q[1])*size+q[0]
    def grid(i):
        z,r=divmod(i,size*size);y,x=divmod(r,size);return x,y,z
    def voxel(q):return tuple(origin[i]+q[i]*slope[i] for i in range(3))
    def edge(a,b):
        nodes=[grid(i) for i in a+b]
        return any(nodes[0][axis] in (0,size-1) and all(p[axis]==nodes[0][axis] for p in nodes) for axis in range(3))
    def src(q):
        world=voxel(q); distance=dot(n,world)+plane[3]
        return index(q),world,0. if abs(distance)<=epsilon else distance
    def finder(i):
        while roots[i]!=i:
            roots[i]=roots[roots[i]];i=roots[i]
        return i
    def triangulate(poly,positive):
        points=[]
        for i,s in enumerate(poly):
            t=poly[(i+1)%len(poly)]
            if (s[2]>=0 if positive else s[2]<=0):points.append(s[1])
            if s[2]*t[2]<0:
                if s[0]>t[0]:s,t=t,s
                points.append(interp(s[1],t[1],s[2]/(s[2]-t[2])))
        if len(points)<3:return []
        q=[tuple(f32(x) for x in p) for p in points]
        result=[]
        for i in range(1,len(q)-1):
            a,b,c=q[0],q[i],q[i+1]
            normal=cross(sub(b,a),sub(c,a));area=math.sqrt(dot(normal,normal))/2
            if area>0:result.append((a,b,c,area))
        return result
    neg_count=0
    for uv in itertools.product(range(size-1),repeat=2):
        a,b=uv
        worlds=[-(plane[3] + n[u]*(origin[u]+slope[u]*x)+n[v]*(origin[v]+slope[v]*y))/n[pivot]
                for x in (a,a+1) for y in (b,b+1)]
        samples=[(w-origin[pivot])/slope[pivot] for w in worlds]
        if max(samples)<0 or min(samples)>size-1: continue
        for z in range(max(0,math.floor(min(samples))-1),min(size-2,math.ceil(max(samples)))+1):
            coord=[0,0,0];coord[u]=a;coord[v]=b;coord[pivot]=z
            corners=[src(tuple(c+o for c,o in zip(coord,off))) for off in CORNERS]
            for tet in TETS:
                points=sorted(corners[i] for i in tet)
                if min(q[2] for q in points)>=0 or max(q[2] for q in points)<0:continue
                poly=[]
                for i,p in enumerate(points):
                    if p[2]==0:poly.append(((p[0],p[0]),p[1],dist[p[0]]))
                    for q in points[i+1:]:
                        if p[2]*q[2]<0:
                            t=p[2]/(p[2]-q[2])
                            poly.append(((p[0],q[0]),interp(p[1],q[1],t),dist[p[0]]+t*(dist[q[0]]-dist[p[0]])))
                if len(poly)<3:continue
                centre=tuple(sum(q[1][j] for q in poly)/len(poly) for j in range(3))
                def angle(s):
                    shift=sub(s[1],centre);return math.atan2(dot(shift,bit),dot(shift,tan))
                poly.sort(key=angle)
                if min(q[2] for q in poly)<0:neg_count+=len(triangulate(poly,False))
                if max(q[2] for q in poly)<=0:continue
                j=len(roots);roots.append(j);owns.append(any(dist[q[0]]<0 for q in points));cut.append(poly)
                for i,s in enumerate(poly):
                    t=poly[(i+1)%len(poly)]
                    if s[2]<=0 and t[2]<=0: continue
                    if s[2]>0 and edge(s[0],s[0]) or edge(s[0],t[0]):touched.add(j)
                    k=tuple(sorted((s[0],t[0])))
                    other=keys.setdefault(k,j)
                    if other!=j:roots[finder(j)]=finder(other)
    ext={finder(a) for a in touched}
    groups=collections.defaultdict(list)
    bound=set()
    for j,poly in enumerate(cut):
        group=finder(j)
        if group not in ext:
            groups[group].extend(triangulate(poly,True))
            if owns[j]:bound.add(group)
    out=[]
    for group,tris in groups.items():
        if not tris:continue
        vertices={p for t in tris for p in t[:3]}
        area=sum(t[3] for t in tris)
        center=[sum(t[3]*sum(p[j] for p in t[:3])/3 for t in tris)/area for j in range(3)]
        out.append(dict(triangles=len(tris),areaMm2=round(area*1e6,8),seedsWallBinding=group in bound,
                        centroidMm=[round(q*1000,5) for q in center],
                        boundsMm=[[round(fn(p[j] for p in vertices)*1000,5) for j in range(3)] for fn in (min,max)]))
    return dict(plane=plane,tissueTriangles=neg_count,lumenTriangles=sum(x["triangles"] for x in out),
                apertures=sorted(out,key=lambda x:-x["areaMm2"]))


import sys
import author
from concurrent.futures import ProcessPoolExecutor

def tooth_sites():
    sites={}
    for jaw,arch in ((1,"maxillary"),(-1,"mandibular")):
        for side,laterality in ((1,"left"),(-1,"right")):
            for i in range(8):
                iri=f"{author.ASSET_IRI}#{arch}-{laterality}-tooth-{i+1}"
                sites[iri]=(i,side,jaw)
    return sites

def centre(site,y):
    i,side,jaw=site
    x,z,_,_=author.tooth_frame(i,side,jaw)
    return (x+side*.085*max(0,y-8))/1000,jaw*y/1000,(z-.045*max(0,y-8))/1000

def section_sites(report, tissue, pitch, target):
    """Register positive cut groups to quantified actual inner wall contours."""
    contours=author.cut_contours(tissue,report["plane"])
    correct=[]; rejected=[]; mapped=set()
    for loop in contours["cavities"]:
        m=loop["centroidM"]
        site=min(tooth_sites().items(),key=lambda row:math.dist(m,centre(row[1],abs(m[1])*1000)))
        if math.dist(m,centre(site[1],abs(m[1])*1000))>.0013:
            continue
        bounds=loop["boundsM"]
        ylo,yhi=sorted(abs(bounds[i][1]) for i in (0,1))
        target_bounds=(.00366,.0074) if target==0 else (.00825,.0166)
        if ylo>=target_bounds[0] and yhi<=target_bounds[1]:
            mapped.add(site[0])
            correct.append((site[0],loop))
    scored=[]
    for aperture in report["apertures"]:
        m=tuple(x/1000 for x in aperture["centroidMm"])
        bbox=[[x/1000 for x in row] for row in aperture["boundsMm"]]
        matches=[]
        for iri,wall in correct:
            err=math.dist(m,wall["centroidM"])
            coverage=wall["areaMm2"]
            wb=wall["boundsM"]
            if err > min(.001, .9*math.hypot(pitch[0],pitch[2])) or not (.28*coverage<=aperture["areaMm2"]<=1.45*coverage):
                continue
            if any(bbox[0][k]<wb[0][k]-.72*pitch[k] or bbox[1][k]>wb[1][k]+.72*pitch[k] for k in (0,2)):
                continue
            matches.append((err,iri,wall))
        if len(matches)==1 and aperture["seedsWallBinding"]:
            err,iri,wall=matches[0]
            scored.append({**aperture,"toothIri":iri,"meshContour":wall,"centroidSeparationMm":err*1000})
        else:
            rejected.append({**aperture,"registrationCandidates":[i for _,i,_ in matches]})
    report.update(target=target,sourceContourCount=len(correct),sites=scored,unregisteredApertures=rejected,
                  genuineLumenTriangles=sum(row["triangles"] for row in scored),
                  windingOpenVertices=contours["openVertices"],nativeWallContourCount=contours["wallAndCavityContourCount"])
    return report

def init_pool(field_file,leaf):
    global LATTICE,TISSUE,PITCH
    LATTICE,_,_=ns["read_lattice"](field_file.read_bytes())
    TISSUE=author.mesh_surface(leaf)
    n,lo,hi,_=LATTICE
    PITCH=tuple((b-a)/(n-1) for a,b in zip(lo,hi))

def scan_trial(row):
    key,plane,target=row
    report=aperture_report(LATTICE,plane)
    return {"key":key,**section_sites(report,TISSUE,PITCH,target)}

def trial_rows(group):
    target=0 if group.startswith("chamber") else 1
    jaw=-1 if group.endswith("lower") else 1
    ranges=(4.4,4.8,5.2,5.6,6,6.4,6.8,7.15) if target==0 else (8.35,8.55,8.8,9,9.2,9.45,9.8,10.2,10.8,11.3)
    for height in ranges:
        for sx,sz in ((0,0),(.014,-.029),(-.020,.021)):
            scale=math.hypot(sx,1,sz)
            y=height*jaw
            yield f"{group}-{height:g}-{sx:g}-{sz:g}",(sx/scale,1/scale,sz/scale,-y/1000/scale),target

def route_audit(candidate):
    root=author.HERE/candidate
    (leaf,field),_=author.fields(candidate)
    lattice,levels,ids=ns["read_lattice"](field.read_bytes())
    n,lo,hi,vals=lattice
    labels,counts,pitch=component_labels(lattice,None)
    probes={}
    heights=(4.5,5.2,6.0,7.2,8.3,9.4,10.6,11.8,13.0,14.2,15.4,16.1)
    all_routes={}
    for iri,site in tooth_sites().items():
        rows=[]
        for height in heights:
            p=centre(site,height)
            c=tuple(round((q-a)/h) for q,a,h in zip(p,lo,pitch))
            candidates=[]
            for x,y,z in product(*(range(k-1,k+2) for k in c)):
                i=(z*n+y)*n+x
                world=tuple(a+k*h for a,k,h in zip(lo,(x,y,z),pitch))
                m=math.dist(world,p)*1000
                if vals[i]>0 and m<.76:
                    comp=labels[i]
                    candidates.append((m,comp,i,(x,y,z),vals[i]))
            nearby=min(candidates,default=None)
            q={"heightMm":height,"sourceCentreM":p,"nativeInterpolatedDistanceM":ns["distance"](lattice,p)}
            if nearby:
                m,comp,i,node,value=nearby
                q.update(sample=list(node),offsetMm=m,component=comp,componentSize=counts[comp-1][0],
                         exterior=bool(counts[comp-1][1]),distanceM=value)
            rows.append(q)
        all_routes[iri]=rows
    from collections import Counter
    sites_per_component=Counter()
    for rows in all_routes.values():
        sites_per_component.update({row["component"] for row in rows if "component" in row})
    for iri,rows in all_routes.items():
        components={r.get("component") for r in rows}
        probes[iri]={"samples":rows,"continuesChamberToProximalCanal":len({r.get("component") for r in rows[:6]})==1 and
                     all(r.get("component",0)>0 and not r.get("exterior") and sites_per_component[r["component"]]==1
                         for r in rows[:6]),
                     "continuesThroughFiniteCanal":len(components)==1 and None not in components and
                     all(not r.get("exterior") and sites_per_component[r["component"]]==1 for r in rows)}
    native_apex=author.lumen_route_apex(leaf,5) if candidate=="native-b" else None
    report=author.licensed(sourceLeaf=author.pin(leaf),sourceSdfb=author.pin(field),effectiveGrid=n,
                           pitchesMm=[h*1000 for h in pitch],levels=dict(levels),adjacency="D14 tetrahedral edges",
                           apicalApproach=native_apex,sites=probes)
    author.write_json(root/"signed-route-audit.json",report)
    print(json.dumps({"grid":n,"pitch":report["pitchesMm"],"isolatedProximal":sum(r["continuesChamberToProximalCanal"] for r in probes.values()),
                      "isolatedFinite":sum(r["continuesThroughFiniteCanal"] for r in probes.values())}))

def scan(candidate,group):
    target=0 if group.startswith("chamber") else 1
    leaf,field=author.fields(candidate)[target]
    rows=tuple(trial_rows(group))
    out=[]
    with ProcessPoolExecutor(max_workers=2,initializer=init_pool,initargs=(field,leaf)) as pool:
        for result in pool.map(scan_trial,rows):
            out.append(result)
            print(result["key"],result["lumenTriangles"],result["genuineLumenTriangles"],
                  len(result["sites"]),len(result["unregisteredApertures"]),flush=True)
    folder=author.HERE/candidate
    author.write_json(folder/f"{group}-scan.json",author.licensed(leaf=author.pin(leaf),field=author.pin(field),trials=out))



def cast_contains(tris, point):
    """Exact ray parity in one native cast; generic direction avoids lattice/mesh ties."""
    direction=(1.,.170112896,.27118284)
    hits=[]
    for a,b,c in tris:
        u,v=sub(b,a),sub(c,a)
        h=cross(direction,v)
        det=dot(u,h)
        if abs(det)<1e-14:
            continue
        delta=sub(point,a)
        first=dot(delta,h)/det
        if not 0<=first<=1:
            continue
        q=cross(delta,u)
        second=dot(direction,q)/det
        if second>=0 and first+second<=1:
            t=dot(v,q)/det
            if t>1e-11:
                hits.append(t)
    unique=[]
    for t in sorted(hits):
        if not unique or t-unique[-1]>1e-9:
            unique.append(t)
    return len(unique)%2==1


def anatomical_paths(candidate, geometry_candidate):
    root=author.HERE/candidate
    (leaf,field),_=author.fields(candidate)
    cast=author.HERE/geometry_candidate/"geometry"/"export"/"pulp-cast.10d"
    lattice,levels,ids=ns["read_lattice"](field.read_bytes())
    n,lo,hi,vals=lattice
    labels,sizes,pitch=component_labels(lattice,None)
    dir14=[tuple(sign*k for k in v) for sign in (-1,1) for v in product((0,1),repeat=3) if any(v)]
    def to_world(node):
        return tuple(a+i*h for a,i,h in zip(lo,node,pitch))
    def val(node):
        x,y,z=node
        return vals[(z*n+y)*n+x]
    def ix(node):
        x,y,z=node
        return (z*n+y)*n+x
    def adjust(node,delta):
        return tuple(x+y for x,y in zip(node,delta))
    cast_parts=author.components(cast)
    records={}
    for iri,site in tooth_sites().items():
        frame=centre(site,6.)
        cloud,tris,_=min(cast_parts,key=lambda r:math.dist(frame,tuple(sum(p[i] for p in r[0])/len(r[0]) for i in range(3))))
        low,high=[[f(x[i] for x in cloud) for i in range(3)] for f in (min,max)]
        ranges=[range(max(0,math.ceil((a-o)/h)),min(n,math.floor((b-o)/h)+1))
                for a,b,o,h in zip(low,high,lo,pitch)]
        nodes={node for node in product(*ranges) if val(node)>0 and cast_contains(tris,to_world(node))}
        entries=sorted((node for node in nodes if 4.5<=abs(to_world(node)[1])*1000<=6.2),
                       key=lambda node:math.dist(to_world(node),centre(site,5.2)))
        parents={}
        targets={}
        crossings=[]
        if entries:
            start=entries[0]
            parents[start]=None
            pending=collections.deque([start])
            while pending:
                node=pending.popleft()
                p=to_world(node)
                for delta in dir14:
                    nxt=adjust(node,delta)
                    if min(nxt)<0 or max(nxt)>=n or nxt in parents or val(nxt)<=0:
                        continue
                    q=to_world(nxt)
                    if nxt not in nodes:
                        if labels[ix(nxt)] and sizes[labels[ix(nxt)]-1][1] and len(crossings)<100:
                            crossings.append((p,q))
                        continue
                    if not cast_contains(tris,interp(p,q,.5)):
                        continue
                    parents[nxt]=node
                    pending.append(nxt)
            for key,station,tol in (("selectedRoot",8.35,.56),("proximalRoot",9.4,.56),("midRoot",12.0,.62),
                                    ("farModelledRoot",15.6,.60),("apicalApproach",18.65,.57)):
                possible=[node for node in parents if abs(abs(to_world(node)[1])*1000-station)<=tol]
                if not possible:
                    continue
                walk=min(possible,key=lambda node:math.dist(to_world(node),centre(site,station)))
                chain=[]
                while walk is not None:
                    chain.append({"node":walk,"positionM":to_world(walk),"positiveDistanceM":val(walk)})
                    walk=parents[walk]
                targets[key]=chain[::-1]
            reachable=labels[ix(start)]
            exterior=bool(sizes[reachable-1][1])
        else:
            exterior=None
        records[iri]={"nativePositiveSitesInsideCast":len(nodes),"meshBoundD14ReachedNodes":len(parents),
                      "globalSignedComponentTouchesExterior":exterior,"positiveD14EdgesLeavingCastCountRetained":len(crossings),
                      "nearestLateralEscapeFromRadicularCenterline":min(crossings,key=lambda pair:abs(abs(pair[0][1])-.00835),default=None),
                      "witnesses":targets}
    totals={k:sum(k in r["witnesses"] for r in records.values())
            for k in ("selectedRoot","proximalRoot","midRoot","farModelledRoot","apicalApproach")}
    report=author.licensed(sourceLeaf=author.pin(leaf),sourceSdfb=author.pin(field),sourceNativeCast=author.pin(cast),
                           effectiveGrid=n,pitchMm=[v*1000 for v in pitch],totals=totals,sites=records,
                           scope="D14 positive nodes inside each immutable native pulp cast with midpoint containment per edge. The unconstrained native D14 component is measured separately.")
    author.write_json(root/"mesh-registered-signed-paths.json",report)
    print(json.dumps(totals))



def selected_receipt(candidate, cut_directory, geometrical_candidate):
    capture=author.HERE/candidate
    cut_path=author.HERE/cut_directory
    route_file=capture/"mesh-registered-signed-paths.json"
    routes=json.loads(route_file.read_text(encoding="utf-8"))
    can_use_a=candidate=="native-a"
    candidates=(
        (("axial-upper-chamber-5.2",) if can_use_a else ("axial-pulp-chambers","alternate-axial-pulp-chambers"),0,"axial-pulp-chambers",
         "Axial section through the maxillary coronal pulp chambers"),
        (("axial-upper-radicular-8.35","axial-upper-radicular-8.6") if can_use_a else
         ("axial-proximal-radicular-canals","alternate-axial-proximal-radicular-canals","oblique-radicular-canals"),1,
         "sagittal-incisor-molar","Transverse section through anatomically matched maxillary proximal radicular pulp"),
    )
    selected=[]
    audit=[]
    for keys,target,roster,label in candidates:
        leaf,field=author.fields(candidate)[target]
        init_pool(field,leaf)
        for key in keys:
            descriptor=cut_path/"export"/"sections"/f"{key}.json"
            d=json.loads(descriptor.read_text(encoding="utf-8"))
            assert d["source_sha256"]==author.sha(leaf) and d["source_kind"]=="10d"
            cap=[pg for pg in d["pick_groups"] if pg["surface_region"]==2]
            assert len(cap)==1 and cap[0]["iri"]==author.CAVITIES[target]
            replay=scan_trial((key,d["plane_abcd"],target))
            assert replay["lumenTriangles"]==d["lumen_triangles"] and replay["tissueTriangles"]==d["cut_wall_triangles"]
            for r in replay["sites"]:
                witness=routes["sites"][r["toothIri"]]["witnesses"]
                r["positiveMeshBoundSelectedRoot"]=bool(witness.get("selectedRoot"))
                r["positiveMeshBoundProximalRoot"]=bool(witness.get("proximalRoot"))
                r["positiveMeshBoundMidRoot"]=bool(witness.get("midRoot"))
                r["positiveMeshBoundFarModelledRoot"]=bool(witness.get("farModelledRoot"))
                r["positiveMeshBoundApicalApproach"]=bool(witness.get("apicalApproach"))
            data={"key":key,"target":target,"roster":roster,"label":label,"plane":d["plane_abcd"],
                  "wallIri":author.WALL,"lumenIri":author.CAVITIES[target],
                  "leaf":author.pin(leaf),"field":author.pin(field),"descriptor":author.pin(descriptor),
                  "sectionVariant":"9d same tissue and patient frame" if target==1 else "Exact axial reference",
                  "reason":"The exact sagittal cut traverses both a chamber and its downstream canal. An axial level just downstream of the chamber verifies independently registered root contours." if target==1 else
                           "This axial level lies within the modeled coronal chambers and precedes the radicular portions of the tooth profiles.",
                  "angleDegrees":math.degrees(math.acos(abs(d["plane_abcd"][0]))) if target==1 else 0,
                  "nativeWallTriangles":d["cut_wall_triangles"],"nativeLumenTriangles":d["lumen_triangles"],
                  "genuineLumenTriangles":replay["genuineLumenTriangles"],"sites":replay["sites"],
                  "unregisteredApertures":replay["unregisteredApertures"],"meshWallContours":replay["nativeWallContourCount"],
                  "meshOpenVertices":replay["windingOpenVertices"],"nativePick":cap[0]}
            audit.append(data)
            if replay["genuineLumenTriangles"]>=450 and not replay["unregisteredApertures"] and not replay["windingOpenVertices"]:
                selected.append(data)
                break
    complete=len(selected)==2
    info=author.licensed(releaseCandidate=complete,replayed=audit,sections=selected,
                        physicalGeometryCandidate=geometrical_candidate)
    author.write_json(capture/"candidate-cap-readback.json",info)
    print(json.dumps([(r["key"],r["nativeLumenTriangles"],r["genuineLumenTriangles"],len(r["sites"]),len(r["unregisteredApertures"]),sum(s["positiveMeshBoundSelectedRoot"] for s in r["sites"])) for r in audit]))
    if not complete:
        return
    exact=[]
    native_mesh=author.mesh_surface(author.fields(candidate)[0][0])
    for i,(key,plane) in enumerate(author.CARDINAL_CONTROLS.items()):
        desc_path=cut_path/"export"/"section-controls"/f"{key}.json"
        d=json.loads(desc_path.read_text(encoding="utf-8"))
        leaf,field=author.fields(candidate)[i]
        assert d["source_sha256"]==author.sha(leaf)
        exact.append({"key":key,"descriptor":author.pin(desc_path),"leaf":author.pin(leaf),"field":author.pin(field),
                      "plane":plane,"nativeTissueTriangleCount":d["cut_wall_triangles"],
                      "actualContours":author.cut_contours(native_mesh,plane),
                      "scope":"Exact same-frame morphology control. It crosses both coronal and radicular spaces. Its positive geometry is a raw control and has no scored target assignment."})
    scope=("Adult teaching dentition with 32 separately registered permanent tooth positions. Continuous native pulp chambers and "
           "single representative tapered canal profiles occupy all tooth positions. Eight discrete modeled periodontal collar witnesses "
           "and four alveolar cortex flanges preserve the occlusal teaching frame. Selected full-arch native sections independently identify "
           f"{len(selected[0]['sites'])} chamber sites and {len(selected[1]['sites'])} proximal radicular sites. "
           f"Native pick totals are {selected[0]['genuineLumenTriangles']} coronal and {selected[1]['genuineLumenTriangles']} radicular triangles. "
           "The same-frame mesh-registered D14 witnesses independently test intraluminal station continuity.")
    open_scope=("The 64 cubed full native field aliases physically separate tooth lumina to the external signed component in three dimensions. "
                "The signed paths are certified only where they stay inside each registered native lumen cast. The selected planar pick components are isolated within their own planes. "
                "Physiological and clinical patency and complete branching of premolar and molar root systems remain open. "
                "There is one representative main canal per tooth, with simplified posterior lobed external root envelopes. "
                "The model covers eight discrete periodontal collars and idealized cortex flanges. External and patient-specific validation remain open. ")
    if geometrical_candidate == "native-a":
        open_scope+=("All modeled canal boundaries end in a finite closure at station |Y|=16.5 mm, with outer tooth reference tips extending from 19.2 to 22.2 mm. "
                     "No source in this candidate has an anatomical apical opening.")
    else:
        open_scope+=("The upper-left first-molar native mesh proves a continuous centerline through one real apical opening. "
                     "The other 31 reference routes end at |Y|=16.5 mm finite modeling crops before their external apices at |Y|=19.2–22.2 mm. "
                     "Subvoxel apical flow is not established by the whole-arch grid.")
    author.write_json(capture/"selected-section-audit.json",author.licensed(scope=scope,openScope=open_scope,
        sections=selected,exactControls=exact,geometryCandidate=geometrical_candidate,routeWitness=author.pin(route_file),
        grid=routes["effectiveGrid"],pitchMm=routes["pitchMm"],nativeMeshRegisteredRouteTotals=routes["totals"]))


if __name__=="__main__":
    candidate,command=sys.argv[1:3]
    if command=="routes":
        route_audit(candidate)
    elif command=="paths":
        anatomical_paths(candidate,sys.argv[3])
    elif command=="select":
        selected_receipt(candidate,sys.argv[3],sys.argv[4])
    else:
        scan(candidate,command)

