"""Generate the widened ridge box without editing the original proof modules.

In an empty proof directory, with the published RidgeTile dependencies available,
run python phase36_joint_widen.py /path/to/outputs /path/to/proof-directory.
Compile the generated files in the printed order.
"""
from pathlib import Path
import sys

source,target=map(Path,sys.argv[1:])
target.mkdir(exist_ok=True,parents=True)
names=('RidgeParameters','RidgeGeometry','RidgeTile')
for name in names:
    txt=(source/(name+'.lean')).read_text(encoding='utf-8-sig')
    if name==names[0]:
        for old,new in [('29/50\u2264L','577/1000\u2264L'),('\u03b4\u226447/1000','\u03b4\u22641/20'),
                        ('799/10000\u2264f.C0-1/2','769/10000\u2264f.C0-1/2')]:
            assert txt.count(old)==1,old
            txt=txt.replace(old,new)
    for name1 in names:
        txt=txt.replace(name1,'Joint'+name1)
    path=target/('Joint'+name+'.lean')
    path.write_text(txt,encoding='utf-8')
    print(path.name)
