"""Match the board 0219 and capacity-55 single-layer catalogues over F_7^2.

Run: python work/phase36_joint_orbits.py [--board-log path] [--maps output.tsv].
The default downloads only the pinned public input. Python standard library.
"""
from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from hashlib import sha1
from itertools import combinations
from pathlib import Path
import re
from urllib.request import urlopen

P = 7
ORDER = 49 * 48 * 42
BOARD_COMMIT = 'b7dbf8a39ee061315a5180d8ff5ada28c1ef8d1d'
BOARD_URL = ('https://raw.githubusercontent.com/ReSparkOS/open-math-agents/'
             + BOARD_COMMIT + '/attachments/0219/z7_max19_orbits.log')


def verified_text(data, expected):
    data = data.replace(b'\r\n', b'\n')
    oid = sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    if oid != expected:
        raise ValueError(f'input hash mismatch: {oid} vs {expected}')
    return data.decode('utf-8')


def det(u, v):
    return (u[0]*v[1] - u[1]*v[0]) % P


def sub(a, b):
    return ((a[0]-b[0]) % P, (a[1]-b[1]) % P)


def mask(points):
    return sum(1 << (P*x+y) for x, y in points)


def signatures(S):
    """Affinely invariant colors: peeling round and multiset of line counts at a site."""
    points = set(S)
    rounds = {}
    i = 0
    while points:
        middles = {((4*(a[0]+b[0])) % P, (4*(a[1]+b[1])) % P)
                   for a, b in combinations(points, 2)}
        exposed = points - middles
        if not exposed:
            raise ValueError('non-peelable catalogue member')
        for x in exposed:
            rounds[x] = i
        points -= exposed
        i += 1

    dirs = [(1, j) for j in range(P)] + [(0,1)]
    colors = {}
    for x in S:
        rays = sorted(sum(det(v, sub(z,x)) == 0 for z in S) for v in dirs)
        colors[x] = (rounds[x], tuple(rays))
    return rounds, colors


def canonical(S):
    """Normalize three noncollinear sites. Rarest colors restrict the tried frames.

    Every restriction is invariant under affine maps, including ties. Sending
    each retained frame to (0,e1,e2) therefore gives a complete orbit invariant.
    The frames attaining the same minimum form a stabilizer torsor.
    """
    rounds, colors = signatures(S)
    def rarest(points):
        counts = Counter(colors[x] for x in points)
        chosen = min(counts, key=lambda key:(counts[key],key))
        return [x for x in points if colors[x] == chosen]

    least = None
    for a in rarest(S):
        for b in rarest(S - {a}):
            u = sub(b,a)
            candidates = [x for x in S if det(u,sub(x,a))]
            for c in rarest(candidates):
                v = sub(c,a)
                inv = pow(det(u,v),-1,P)
                co = [(det(sub(x,a),v)*inv % P,det(u,sub(x,a))*inv % P) for x in S]
                m = mask(co)
                if least is None or m < least:
                    least, frame, count = m, (a,b,c), 1
                elif m == least:
                    count += 1
    return least, frame, count, mask(x for x in rounds if rounds[x] == 0)


def affine_map(fr, to):
    """Coefficients (a,b,c,d,u,v) for a map from frame fr to frame to."""
    o,s,t=fr
    u,v=sub(s,o),sub(t,o)
    i=pow(det(u,v),-1,P)
    O,S,T=to
    U,V=sub(S,O),sub(T,O)
    def image(x):
        w=sub(x,o)
        r=det(w,v)*i % P
        s=det(u,w)*i % P
        return ((O[0]+r*U[0]+s*V[0]) % P,(O[1]+r*U[1]+s*V[1]) % P)
    offset=image((0,0))
    col1,col2=sub(image((1,0)),offset),sub(image((0,1)),offset)
    return (col1[0],col2[0],col1[1],col2[1],*offset)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--board-log', type=Path)
    parser.add_argument('--maps', type=Path)
    args=parser.parse_args()
    prior=Path(__file__).with_name('phase7_seven_orbits.txt')
    old=verified_text(prior.read_bytes(),'f7c184bd090a88b0cd9b6b2f53c2f92cb95f9ca6')
    if args.board_log:
        blob=args.board_log.read_bytes()
    else:
        with urlopen(BOARD_URL,timeout=30) as stream:
            blob=stream.read()
    board=verified_text(blob,'4b1bc62ca1d1d81a66e074062b6bb03b222152f8')

    our={}
    for line,entry in enumerate(old.splitlines(),1):
        m, first=map(int,entry.split())
        S={divmod(x,P) for x in range(49) if m>>x&1}
        k,frame,stab,exposed=canonical(S)
        assert len(S)==19 and mask(S)==m and exposed==first and k not in our
        our[k]=(line,m,S,frame,stab)

    used=set()
    maps=[]
    histogram=Counter()
    same_masks=0
    old_masks={v[1] for v in our.values()}
    for row in board.splitlines()[1:]:
        f=re.fullmatch(r'orbit (\d+) \(size (\d+)\) rep (.+)',row)
        assert f
        group,size=int(f[1]),int(f[2])
        S=set(literal_eval(f[3]))
        assert len(S)==19 and all(0<=x<P and 0<=y<P for x,y in S)
        k,frame,stab,_=canonical(S)
        assert k not in used and k in our
        line,m,target,to,stab2=our[k]
        assert stab2==stab and ORDER//stab==size and ORDER%stab==0
        a,b,c,d,u,v = affine_map(frame,to)
        assert (a*d-b*c)%P and {((a*x+b*y+u)%P,(c*x+d*y+v)%P) for x,y in S}==target
        used.add(k)
        same_masks+=mask(S) in old_masks
        maps.append((group,line,m,a,b,c,d,u,v,size))
        histogram[size]+=1
    assert used==set(our) and sorted(r[0] for r in maps)==list(range(1,90))
    print('matched distinct AGL(2,7) orbits:',len(used))
    print('identical representative masks before affine normalization:',same_masks)
    print('orbit-size counts:',dict(sorted(histogram.items())))
    print('distinct labeled layers:',sum(k*v for k,v in histogram.items()))
    print('unique nontrivial stabilizer (board ID, prior line, prior mask):',
          *(r[:3] for r in maps if r[-1]<ORDER))
    print('coordinate maps directly verified:',len(maps))
    if args.maps:
        header='board_id prior_line prior_mask a b c d u v orbit_size'.split()
        args.maps.write_text('\t'.join(header)+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in maps),
                             encoding='ascii')

if __name__=='__main__':
    main()
