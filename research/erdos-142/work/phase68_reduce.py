import random,subprocess,sys,tempfile
from pathlib import Path
src=Path(sys.argv[1])
mesh=src.read_text().splitlines()
den,ng,_=map(int,mesh[0].split())
allpts=[tuple(map(int,v.split())) for v in mesh[1:]]
target=Path(sys.argv[2]); rng=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 142)
def data(pts):
    return f'{den} {ng} {len(pts)}\n'+''.join(' '.join(map(str,p))+'\n' for p in pts)
with tempfile.TemporaryDirectory() as tmp:
    keyfile=Path(tmp)/'mesh'
    def test(pts):
        keyfile.write_text(data(pts))
        out=subprocess.check_output(['./work/phase68_core',str(keyfile)],text=True).splitlines()
        core={tuple(map(int,s.split())) for s in out[1:]}
        return [p for p in pts if (2*p[0]%den,2*p[1]%den) in core]
    pts=test(allpts)
    for rep in range(3):
        chunk=max(1,len(pts)//5)
        while chunk>=1:
            rng.shuffle(pts)
            i=0
            while i<len(pts):
                shorter=test(pts[:i]+pts[i+chunk:])
                if shorter:
                    pts=shorter
                    target.write_text(data(pts))
                else:i+=chunk
            chunk//=2
    print('minimal by deletion:',len(pts),'sites',flush=True)
