#!/usr/bin/env python3
"""Generate the original Meadow Workshop mesh pack and its rasterized atlas."""
import argparse
import json
import math
import struct
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
COLORS = {
    "grass": "79b85b", "leaf": "4b924d", "darkleaf": "34734a",
    "lime": "afd46b", "mint": "9bd5a5", "soil": "996044",
    "wood": "bc7849", "lightwood": "e5ab67", "darkwood": "694534",
    "cream": "ffe4ab", "white": "fff4d4", "red": "dc5841",
    "coral": "f38357", "gold": "f6bd4f", "blue": "448eab",
    "water": "62bbca", "foam": "b2e2d7", "roof": "b95039",
    "slate": "647d80", "stone": "9aa9a0", "lightstone": "c4c5ac",
    "ink": "35434a", "pink": "ed8e91", "purple": "9d80b6",
    "skin": "bd8058", "orange": "ec8b38", "teal": "348b80",
}
NAMES = ["Explorer", "Neighbor", "Orchard tree", "Golden fruit", "Market stall",
         "Festival banner", "Raised meadow", "Provisions crate", "Garden fountain",
         "Cottage", "Meadow tile", "Flower shrub", "River rock", "Path tile",
         "Picket fence", "Sand tile", "Water tile", "Footbridge", "Lantern", "Windmill"]

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def unit(a):
    n=math.sqrt(dot(a,a))
    return tuple(x/n for x in a) if n>1e-12 else (0,0,0)
def avg(p): return tuple(sum(v[i] for v in p)/len(p) for i in range(3))

class Mesh:
    def __init__(self): self.tris=[]
    def face(self, points, color, inside):
        for i in range(1,len(points)-1):
            p=[points[0],points[i],points[i+1]]
            n=cross(sub(p[1],p[0]),sub(p[2],p[0]))
            if dot(n,n)<1e-16: continue
            if dot(n,sub(avg(p),inside))<0: p[1],p[2]=p[2],p[1]
            self.tris.append((p,color))
    def box(self,c,s,col):
        x,y,z=c; a,b,d=(v/2 for v in s)
        p=[(x+i*a,y+j*b,z+k*d) for i,j,k in
           [(-1,-1,-1),(1,-1,-1),(1,1,-1),(-1,1,-1),
            (-1,-1,1),(1,-1,1),(1,1,1),(-1,1,1)]]
        for f in [(0,1,2,3),(4,5,6,7),(0,4,7,3),(1,5,6,2),(3,2,6,7),(0,1,5,4)]:
            self.face([p[i] for i in f],col,c)
    def cylinder(self,c,r1,r2,h,col,n=10):
        x,y,z=c
        rings=[[(x+r*math.cos(2*math.pi*i/n),y+dy,z+r*math.sin(2*math.pi*i/n))
                 for i in range(n)] for r,dy in [(r1,-h/2),(r2,h/2)]]
        for i in range(n):
            j=(i+1)%n
            self.face([rings[0][i],rings[0][j],rings[1][j],rings[1][i]],col,c)
        for ring in rings: self.face(ring,col,c)
    def ball(self,c,s,col,n=9,m=5):
        x,y,z=c; a,b,d=s
        rings=[]
        for j in range(m+1):
            t=math.pi*j/m
            rings.append([(x+a*math.sin(t)*math.cos(2*math.pi*i/n),
                           y+b*math.cos(t),z+d*math.sin(t)*math.sin(2*math.pi*i/n)) for i in range(n)])
        for j in range(m):
            for i in range(n):
                k=(i+1)%n
                self.face([rings[j][i],rings[j][k],rings[j+1][k],rings[j+1][i]],col,c)
    def roof(self,c,s,col):
        x,y,z=c; a,b,d=(v/2 for v in s)
        p=[(x-a,y-b,z-d),(x+a,y-b,z-d),(x+a,y-b,z+d),(x-a,y-b,z+d),
           (x,y+b,z-d),(x,y+b,z+d)]
        for f in [(0,1,4),(3,2,5),(0,3,5,4),(1,2,5,4),(0,1,2,3)]:
            self.face([p[i] for i in f],col,c)
    def beam(self,a,b,r,col,n=8):
        axis=unit(sub(b,a)); u=unit(cross(axis,(0,1,0) if abs(axis[1])<.9 else (1,0,0)))
        v=cross(axis,u)
        rings=[[tuple(p[k]+r*(u[k]*math.cos(i*2*math.pi/n)+v[k]*math.sin(i*2*math.pi/n)) for k in range(3)) for i in range(n)] for p in (a,b)]
        c=avg([a,b])
        for i in range(n):
            j=(i+1)%n
            self.face([rings[0][i],rings[0][j],rings[1][j],rings[1][i]],col,c)
        for ring in rings: self.face(ring,col,c)
    def pack(self):
        pts=[p for tri,_ in self.tris for p in tri]
        lo=[min(p[k] for p in pts) for k in range(3)]
        hi=[max(p[k] for p in pts) for k in range(3)]
        vertices=[]; indices=[]; lookup={}
        for tri,col in self.tris:
            p=[tuple(2*(v[k]-lo[k])/(hi[k]-lo[k])-1 for k in range(3)) for v in tri]
            normal=unit(cross(sub(p[1],p[0]),sub(p[2],p[0])))
            for v in p:
                item=tuple(round(t,5) for t in (*v,*normal,(list(COLORS).index(col)+.5)/256,.5))
                if item not in lookup:
                    lookup[item]=len(vertices)//8
                    vertices.extend(item)
                indices.append(lookup[item])
        return vertices,indices

def person(m,npc=False):
    # Front faces +Z, with a brim, satchel, boots, scarf and stitched pack.
    for x in [-.19,.19]:
        m.box((x,.19,0),(.22,.38,.25),"darkwood")
        m.box((x,.08,.07),(.25,.16,.4),"soil")
    m.cylinder((0,.65,0),.37,.29,.55,"teal" if npc else "blue",8)
    m.cylinder((0,.93,0),.3,.3,.12,"gold" if npc else "coral",8)
    m.ball((0,1.19,.015),(.28,.29,.26),"skin",10,6)
    for x in [-.11,.11]: m.ball((x,1.2,.246),(.035,.047,.025),"ink",7,4)
    m.ball((0,1.14,.27),(.065,.065,.065),"skin",7,4)
    m.cylinder((0,1.42,0),.42,.42,.065,"lightwood",12)
    m.cylinder((0,1.52,0),.28,.21,.19,"gold",10)
    for x in [-.36,.36]:
        m.beam((x*.8,.84,0),(x*1.25,.47,.05),.095,"blue" if npc else "teal")
        m.ball((x*1.25,.43,.06),(.09,.11,.09),"skin",8,4)
    m.box((0,.68,-.29),(.42,.4,.19),"wood")
    m.box((0,.77,-.39),(.44,.16,.10),"lightwood")
    m.box((.27,.54,.19),(.2,.23,.12),"wood")
    if npc:
        m.box((0,.61,.24),(.32,.33,.055),"cream")
        m.box((0,.78,.27),(.25,.06,.06),"gold")
    else:
        m.box((-.11,.87,.27),(.13,.24,.07),"coral")
        m.box((-.11,.76,.28),(.14,.035,.07),"gold")

def flower(m,x,y,z,col="pink",r=.12):
    m.beam((x,y,z),(x,y+r*2.1,z),r*.17,"leaf",6)
    for i in range(5):
        a=i*2*math.pi/5
        m.ball((x+r*.67*math.cos(a),y+r*2.1,z+r*.67*math.sin(a)),
               (r*.52,r*.42,r*.52),col,6,3)
    m.ball((x,y+r*2.3,z),(r*.4,r*.4,r*.4),"gold",6,3)

def build(i):
    m=Mesh()
    if i in (1,2): person(m,i==2)
    elif i==3:
        m.cylinder((0,.47,0),.16,.11,.94,"wood",9)
        for a in range(5):
            t=a*2*math.pi/5
            x,z=.44*math.cos(t),.44*math.sin(t)
            m.beam((0,.63,0),(x,1.03,z),.065,"wood")
            m.ball((x,1.22,z),(.43,.48,.43),["leaf","grass","lime"][a%3])
            m.ball((x*2.05,1.13,z*2.05),(.14,.15,.14),"red",8,4)
        m.ball((0,1.54,0),(.48,.4,.48),"lime")
    elif i==4:
        m.ball((0,.45,0),(.37,.4,.37),"orange",12,7)
        m.cylinder((0,.85,0),.045,.035,.19,"wood",7)
        m.ball((.17,.92,0),(.2,.07,.1),"leaf",8,4)
    elif i==5:
        for x in [-.8,.8]:
            for z in [-.48,.48]: m.box((x,.72,z),(.09,1.44,.09),"wood")
        m.box((0,.42,.12),(1.72,.13,1.04),"lightwood")
        for x in [-.65,-.32,0,.32,.65]:
            m.box((x,.25,.56),(.25,.36,.08),"wood")
        for j in range(8):
            x=-.87+(j+.5)*1.74/8
            m.box((x,1.42,0),(1.74/8,.12,1.38),"cream" if j%2 else "coral")
            m.box((x,1.31,.66),(1.74/8,.2,.08),"cream" if j%2 else "coral")
        for x in [-.5,-.17,.17,.5]:
            m.ball((x,.59,.27),(.13,.13,.13),"gold" if x<0 else "red",8,4)
    elif i==6:
        m.cylinder((0,.07,0),.46,.46,.14,"stone",12)
        m.box((0,.85,0),(.1,1.6,.1),"wood")
        m.ball((0,1.68,0),(.12,.12,.12),"gold",8,4)
        m.box((.39,1.27,0),(.72,.52,.06),"red")
        m.box((.39,1.27,.04),(.12,.3,.025),"gold")
    elif i==7:
        m.box((0,.26,0),(1.8,.52,1.8),"soil")
        m.box((0,.55,0),(1.84,.16,1.84),"grass")
        for x in [-.65,0,.65]:
            m.box((x,.26,.91),(.28,.14,.025),"lightwood")
    elif i==8:
        m.box((0,.46,0),(.94,.92,.94),"wood")
        for y in [.1,.48,.84]:
            m.box((0,y,.48),(1,.09,.08),"lightwood")
            m.box((.48,y,0),(.08,.09,1),"lightwood")
        m.beam((-.4,.16,.53),(.4,.8,.53),.055,"darkwood",4)
        m.beam((.53,.16,-.4),(.53,.8,.4),.055,"darkwood",4)
    elif i==9:
        m.cylinder((0,.1,0),.8,.8,.2,"stone",14)
        m.cylinder((0,.27,0),.69,.8,.18,"lightstone",14)
        m.cylinder((0,.37,0),.65,.65,.035,"water",14)
        m.cylinder((0,.62,0),.17,.12,.5,"stone",10)
        m.cylinder((0,.85,0),.16,.42,.17,"lightstone",12)
        m.cylinder((0,.95,0),.35,.35,.04,"water",12)
        m.ball((0,1.04,0),(.1,.15,.1),"foam",8,4)
    elif i==10:
        m.box((0,.48,0),(1.5,.96,1.3),"cream")
        m.roof((0,1.15,0),(1.8,.65,1.6),"roof")
        m.box((.49,1.37,-.35),(.22,.48,.23),"stone")
        m.box((0,.29,.66),(.35,.58,.07),"wood")
        for x in [-.5,.5]:
            m.box((x,.62,.67),(.3,.31,.08),"darkwood")
            m.box((x,.62,.72),(.21,.23,.04),"water")
            m.box((x,.62,.75),(.025,.25,.025),"cream")
        for z in [-.32,.32]:
            m.box((.76,.57,z),(.06,.35,.32),"darkwood")
            m.box((.80,.57,z),(.035,.25,.24),"water")
            m.box((.825,.57,z),(.025,.26,.025),"cream")
        m.box((0,.06,0),(1.57,.12,1.37),"wood")
        for z in [-.58,-.28,.02,.32,.62]:
            m.beam((.88,.84,z),(.05,1.46,z),.019,"coral",4)
            m.beam((-.88,.84,z),(-.05,1.46,z),.019,"coral",4)
    elif i==11:
        m.box((0,.08,0),(1.8,.16,1.8),"grass")
        for x,z in [(-.62,-.4),(.4,.45),(.57,-.5),(-.35,.48)]:
            m.beam((x,.16,z),(x+.04,.3,z),.035,"lime",5)
    elif i==12:
        for x,z in [(-.45,0),(.1,-.2),(.5,.2),(-.12,.35)]:
            m.ball((x,.23,z),(.34,.27,.34),"leaf",8,4)
        for x,z,c in [(-.42,0,"pink"),(.05,-.2,"purple"),(.45,.2,"gold"),(-.1,.34,"white")]:
            flower(m,x,.29,z,c,.13)
    elif i==13:
        m.ball((0,.32,0),(.8,.43,.63),"slate",8,4)
        m.ball((-.2,.5,-.1),(.5,.28,.47),"stone",8,4)
        m.ball((.55,.14,.3),(.28,.21,.3),"lightstone",7,4)
    elif i==14:
        m.box((0,.055,0),(1.8,.11,1.8),"soil")
        for x in [-.58,0,.58]:
            for z in [-.57,0,.57]:
                m.box((x,.13,z),(.52,.08,.52),"lightstone" if int((x+z)*10)%2 else "stone")
    elif i==15:
        for x in [-.8,-.4,0,.4,.8]:
            m.box((x,.45,0),(.13,.9,.13),"lightwood")
            m.roof((x,.94,0),(.13,.12,.13),"lightwood")
        for y in [.28,.65]: m.box((0,y,-.08),(1.8,.11,.1),"wood")
    elif i==16:
        m.box((0,.07,0),(1.8,.14,1.8),"cream")
        for x,z in [(-.56,.42),(.38,-.42),(.6,.6),(-.35,-.54)]:
            m.ball((x,.15,z),(.08,.035,.065),"lightwood",7,3)
    elif i==17:
        m.box((0,.06,0),(1.8,.12,1.8),"water")
        for x,z in [(-.5,-.5),(.35,-.1),(-.2,.55)]:
            m.box((x,.13,z),(.42,.015,.045),"foam")
    elif i==18:
        for j in range(9):
            x=-.84+j*.21
            m.box((x,.22,0),(.19,.12,1.2),"lightwood" if j%2 else "wood")
        for z in [-.53,.53]:
            for x in [-.84,0,.84]: m.box((x,.53,z),(.09,.74,.09),"wood")
            m.box((0,.8,z),(1.8,.09,.09),"lightwood")
    elif i==19:
        m.cylinder((0,.08,0),.29,.29,.16,"stone",10)
        m.cylinder((0,.57,0),.07,.055,.95,"darkwood",8)
        m.cylinder((0,1.02,0),.23,.23,.09,"wood",8)
        m.cylinder((0,1.23,0),.16,.18,.35,"gold",8)
        m.cylinder((0,1.44,0),.26,.05,.19,"roof",8)
    elif i==20:
        m.cylinder((0,.72,0),.58,.37,1.44,"cream",10)
        m.cylinder((0,1.48,0),.44,.12,.33,"roof",10)
        m.box((0,.26,.5),(.23,.48,.09),"wood")
        m.beam((0,1.21,.3),(0,1.21,.72),.12,"wood")
        for a in range(4):
            t=a*math.pi/2+.36
            end=(.82*math.cos(t),1.21+.82*math.sin(t),.72)
            m.beam((0,1.21,.72),end,.045,"wood",6)
            for f in [.52,.72]:
                x=f*math.cos(t); y=1.21+f*math.sin(t)
                m.ball((x,y,.72),(.15,.15,.045),"lightwood",6,3)
    return m

def png(path,w,h,rgba):
    def chunk(tag,data):
        return struct.pack(">I",len(data))+tag+data+struct.pack(">I",zlib.crc32(tag+data)&0xffffffff)
    raw=b"".join(b"\0"+bytes(rgba[y*w*4:(y+1)*w*4]) for y in range(h))
    path.write_bytes(b"\x89PNG\r\n\x1a\n"+chunk(b"IHDR",struct.pack(">IIBBBBB",w,h,8,6,0,0,0))
                     +chunk(b"IDAT",zlib.compress(raw,9))+chunk(b"IEND",b""))

def rgb(col):
    return tuple(int(col[k:k+2],16) for k in (0,2,4))

def raster(vertices,indices,aspect):
    # Orthographic triangle rasterization with a depth buffer. Render at 2x
    # and resolve premultiplied coverage into a transparent tile.
    size=384
    eye=unit((1.35,1.12,1.65))
    right=unit(cross((0,1,0),eye))
    up=cross(eye,right)
    light=unit((-0.7,1.6,1.1))
    points=[tuple(vertices[j+k]*aspect[k] for k in range(3)) for j in range(0,len(vertices),8)]
    proj=[(dot(p,right),-dot(p,up),dot(p,eye)) for p in points]
    minx,maxx=min(p[0] for p in proj),max(p[0] for p in proj)
    miny,maxy=min(p[1] for p in proj),max(p[1] for p in proj)
    scale=(size-54)/max(maxx-minx,maxy-miny)
    cx,cy=(minx+maxx)/2,(miny+maxy)/2
    proj=[((x-cx)*scale+size/2,(y-cy)*scale+size/2,z) for x,y,z in proj]
    depth=[-1e30]*(size*size)
    pixels=bytearray(size*size*4)
    colors=list(COLORS.values())
    for t in range(0,len(indices),3):
        ids=indices[t:t+3]
        a,b,c=(proj[i] for i in ids)
        normal=unit(cross(sub(points[ids[1]],points[ids[0]]),sub(points[ids[2]],points[ids[0]])))
        if dot(normal,eye)<=0: continue
        color=rgb(colors[min(255,int(vertices[ids[0]*8+6]*256))])
        lit=.66+.34*max(0,dot(normal,light))
        col=bytes(min(255,round(v*lit)) for v in color)+b"\xff"
        den=(b[1]-c[1])*(a[0]-c[0])+(c[0]-b[0])*(a[1]-c[1])
        if abs(den)<1e-9: continue
        x0=max(0,math.floor(min(a[0],b[0],c[0])))
        x1=min(size-1,math.ceil(max(a[0],b[0],c[0])))
        y0=max(0,math.floor(min(a[1],b[1],c[1])))
        y1=min(size-1,math.ceil(max(a[1],b[1],c[1])))
        for y in range(y0,y1+1):
            for x in range(x0,x1+1):
                u=((b[1]-c[1])*(x+.5-c[0])+(c[0]-b[0])*(y+.5-c[1]))/den
                v=((c[1]-a[1])*(x+.5-c[0])+(a[0]-c[0])*(y+.5-c[1]))/den
                w=1-u-v
                if min(u,v,w)<-1e-8: continue
                z=u*a[2]+v*b[2]+w*c[2]
                j=y*size+x
                if z>depth[j]:
                    depth[j]=z
                    pixels[j*4:j*4+4]=col
    out=bytearray(192*192*4)
    for y in range(192):
        for x in range(192):
            samples=[(2*y+dy)*size+2*x+dx for dy in range(2) for dx in range(2)]
            visible=[j for j in samples if pixels[4*j+3]]
            if visible:
                off=(y*192+x)*4
                for k in range(3): out[off+k]=sum(pixels[4*j+k] for j in visible)//len(visible)
                out[off+3]=round(255*len(visible)/4)
    return out

def generate(out):
    out.mkdir(parents=True,exist_ok=True)
    models=[]
    atlas=bytearray(960*768*4)
    for i,name in enumerate(NAMES,1):
        mesh=build(i)
        verts,idx=mesh.pack()
        pts=[p for tri,_ in mesh.tris for p in tri]
        aspect=[max(p[k] for p in pts)-min(p[k] for p in pts) for k in range(3)]
        tile=raster(verts,idx,aspect)
        tx,ty=(i-1)%5*192,(i-1)//5*192
        for y in range(192):
            start=((ty+y)*960+tx)*4
            atlas[start:start+192*4]=tile[y*192*4:(y+1)*192*4]
        models.append(dict(id=i,name=name,vertices=verts,indices=idx))
    (out/"models.json").write_text(json.dumps(dict(version=1,models=models),separators=(",",":"))+"\n")
    palette=bytearray()
    for col in list(COLORS.values())+["000000"]*(256-len(COLORS)):
        palette.extend((*rgb(col),255))
    png(out/"palette.png",256,1,palette)
    png(out/"atlas.png",960,768,atlas)

def validate(out):
    data=json.loads((out/"models.json").read_text())
    assert data["version"]==1 and len(data["models"])==20
    triangles=vertices=0
    for i,m in enumerate(data["models"],1):
        v,idx=m["vertices"],m["indices"]
        assert m["id"]==i and m["name"]==NAMES[i-1] and len(v)%8==0 and len(idx)%3==0
        n=len(v)//8
        assert 0<n<=65535 and min(idx)>=0 and max(idx)<n
        for j in range(n):
            p=v[j*8:j*8+3]; normal=v[j*8+3:j*8+6]; u,t=v[j*8+6:j*8+8]
            assert all(math.isfinite(a) and abs(a)<=1.00001 for a in p+normal)
            assert abs(dot(normal,normal)-1)<.0001 and 0<u<1 and t==.5
        for j in range(0,len(idx),3):
            a,b,c=idx[j:j+3]
            p=lambda k:v[k*8:k*8+3]
            normal=v[a*8+3:a*8+6]
            assert dot(cross(sub(p(b),p(a)),sub(p(c),p(a))),normal)>0
        triangles+=len(idx)//3
        vertices+=n
    assert (out/"models.json").stat().st_size<6*1024*1024
    for name,w,h in [("atlas.png",960,768),("palette.png",256,1)]:
        raw=(out/name).read_bytes()
        assert raw[:8]==b"\x89PNG\r\n\x1a\n" and struct.unpack(">II",raw[16:24])==(w,h)
        pos=8; compressed=bytearray()
        while pos<len(raw):
            length=struct.unpack(">I",raw[pos:pos+4])[0]
            tag=raw[pos+4:pos+8]; body=raw[pos+8:pos+8+length]
            assert zlib.crc32(tag+body)&0xffffffff==struct.unpack(">I",raw[pos+8+length:pos+12+length])[0]
            if tag==b"IDAT": compressed.extend(body)
            pos+=length+12
        assert len(zlib.decompress(compressed))==h*(1+4*w)
    print(f"Validated 20 models, {vertices} vertices, {triangles} triangles; "+
          ", ".join(f"{p.name} {p.stat().st_size} bytes" for p in sorted(out.iterdir()) if p.is_file()))

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--output",type=Path,default=ROOT/"assets")
    args=parser.parse_args()
    if not args.check: generate(args.output)
    validate(args.output)
