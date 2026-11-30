"""Specialize the inner three-tag corner at the perspective-seam parameters."""
from pathlib import Path
from fractions import Fraction as F
from phase36_joint_ridge import data,E

here=Path(__file__).resolve().parent
out=here.parent/'outputs'
L,delta,notch,D=F(11,19),F(149981,1900000),F(7481,190000),F(21,380)
_,_,_,A,R,_,_=data(L,delta,notch,D)
old_L,old_notch=F(153,265),F(1,365)
params={
    '209/265': str(A), '9/848':str(D), '37801900001358019/2716038000000000000':str(R),
    '153/530':str(L/2), '321/265':str((3-L)/2),
    '11328900000003869/7738000000000000':str(F(7,4)-L/2+E/2+notch),
}
def specialize(source):
    source=source.replace('JointCorner','HorizonCorner').replace('JointRidge','HorizonRidge')
    for old,new in params.items(): source=source.replace(old,new)
    return source
for module in ('Frame','Hull'):
    source=(out/('JointCorner'+module+'.lean')).read_text('utf8')
    if module=='Frame':
        example=(out/'RisingSeamSupport.lean').read_text('utf8')
        lemma=example.split('private theorem strong_zero')[1].split('private theorem low_or')[0]
        lemma=lemma.replace('201/500','8/25').replace('23/100','1/5').replace('9/20','11/20').replace('207/2000','11/100')
        source=source.replace('#print axioms all_new','theorem clipped_zero_level'+lemma+'#print axioms all_new')
    if module=='Hull':
        source=source.replace('have lowzero := zero_level_min strip','have lowzero := clipped_zero_level strip')
        source=source.replace('have zs := lowzero sc\n      have xc','have xc')
        source=source.replace('· exact c\n      by_cases','· exact c\n      have zs := lowzero sc xc\n      by_cases')
    (out/('HorizonCorner'+module+'.lean')).write_text(specialize(source),encoding='utf8')
source=(here/'phase36_joint_cells_generate.py').read_text('utf8')
source=source.replace('max(F(18,25),row[2][0])','max(F(19,25),row[2][0])')
source=source.replace('F(153,265),F(35,702),F(1,365),F(9,848)','F(11,19),F(149981,1900000),F(7481,190000),F(21,380)')
source=specialize(source)
exec(compile(source,'phase36_joint_cells_generate.py','exec'),{'__file__':str(here/'phase36_joint_cells_generate.py')})
header=(out/'JointCornerHeadline.lean').read_text('utf8').split('theorem explicit_integer_lower_bound')[0]
header=specialize(header.replace('import JointCornerCoefficient',''))
(out/'HorizonCornerHeadline.lean').write_text(header+'#print axioms geometry\nend\nend HorizonCornerHeadline\n',encoding='utf8')

