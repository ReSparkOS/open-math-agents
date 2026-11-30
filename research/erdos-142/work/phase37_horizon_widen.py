"""Widen the checked JointRidge box to delta <= 2/25. The original range is retained."""
from pathlib import Path

out=Path(__file__).resolve().parents[1]/'outputs'
for name in ('RidgeParameters','RidgeGeometry','RidgeTile'):
    src=(out/f'Joint{name}.lean').read_text(encoding='utf-8-sig')
    src=src.replace('JointRidge','HorizonRidge')
    if name=='RidgeParameters':
        for before,after in [('δ≤1/20','δ≤2/25'),
                             ('(f.C0-1/2)≤2/5','(f.C0-1/2)≤5/12')]:
            assert src.count(before)==1,before
            src=src.replace(before,after)
    (out/f'Horizon{name}.lean').write_text(src,encoding='utf-8')
    print('Horizon'+name)
