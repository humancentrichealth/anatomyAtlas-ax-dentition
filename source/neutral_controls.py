
# Copyright (c) 2026 Timothy Charles Holborn
# CC BY-NC-ND 4.0 https://creativecommons.org/licenses/by-nc-nd/4.0/
import json,math
import author as a

def inspect_controls():
    a.RUN="canonical-neutral-controls"
    b=a.HERE/"native-b"
    root=b/"morphology-controls"
    cut=b/"scored-native-cuts"
    old=json.loads((b/"selected-section-audit.json").read_text())
    controls=[]
    for data in old["exactControls"]:
        key,plane=data["key"],data["plane"]
        path=root/"export"/"section-controls"/f"{key}.10d"
        views={name:a.pin(root/f"{key}-views"/f"{name}-view-assumed.png") for name in ("front","side","three-quarter")}
        triangles=a.mesh_surface(path)
        def distance(vertex):
            return sum(p*q for p,q in zip(plane,vertex))+plane[3]
        def area(face):
            start,middle,end=face
            ab=[v-u for u,v in zip(start,middle)]
            ac=[v-u for u,v in zip(start,end)]
            return .5*math.hypot(*(ab[(i+1)%3]*ac[(i+2)%3]-ab[(i+2)%3]*ac[(i+1)%3] for i in range(3)))
        maximum_cull_residual=max(0,-min(distance(v) for face in triangles for v in face))
        planar_vertices={v for face in triangles for v in face if abs(distance(v))<.000002}
        flat_faces=[face for face in triangles if all(abs(distance(v))<1e-7 for v in face)]
        nondegenerate_planar_faces=sum(area(face)>0 for face in flat_faces)
        assert maximum_cull_residual<.000003 and planar_vertices and not nondegenerate_planar_faces
        identity=a.identity_from_10d(path)
        assert not identity["has_sdfb"] and not identity["has_skl2"]
        controls.append(dict(key=key,plane=plane,controlsMode="native-uncapped-tissue-dissection",
            memberKey=f"outputs/section-controls/{key}.10d",controlLeaf=a.pin(path),sourceFullArchLeaf=data["leaf"],
            views=views,sourceMeshContours=data["actualContours"],planarityToleranceM=1e-7,
            observedPlanarBoundaryVertices=len(planar_vertices),beyondRetainedHalfM=maximum_cull_residual,
            lumenPicking=False,tissueCapTriangles=nondegenerate_planar_faces))
    for item in old["sections"]:
        descriptor=a.pin(cut/"export"/"sections"/f"{item['key']}.json")
        assert descriptor["sha256"]==item["descriptor"]["sha256"]
        item["descriptor"]=descriptor
    old["exactControls"]=controls
    receipt=b/"selected-section-audit-neutral-controls.json"
    a.write_json(receipt,old)
    print([(c["key"],c["observedPlanarBoundaryVertices"],c["beyondRetainedHalfM"]) for c in controls],flush=True)
    a.pack("native-b",cut,receipt)

if __name__=="__main__":
    inspect_controls()

