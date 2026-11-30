"""Build the checked rational window at L=18/31, e=1e-9 and delta=23/500."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import argparse
import phase27_flat_witness as flat
from phase27_flat_inner_source import inclusion
from phase30_ridge_area_blocks import generate_blocks


OUT=Path(__file__).resolve().parents[1]/'outputs'
fdefs='RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved'


def footprint(parts,roof):
    s=inclusion(parts,roof)
    s=s.replace('import FlatCornerWindow\nimport FlatCornerFootprint',
                'import RidgeAreaWindow\nimport RidgeParameters')
    s=s.replace('FlatCornerWindow','RidgeAreaWindow').replace('FlatCornerInner','RidgeFootprint')
    s=s.replace('open RationalTrapezoidMass FlatCornerGeometry FlatCornerTile',
                'open RationalTrapezoidMass RefinedRowGeometry\nopen RidgeParameters (improved)')
    s=s.replace('abbrev trim := FlatCornerGeometry.ε\nabbrev finiteTile := FlatCornerTile.tile FlatCornerTile.scorePatch',
                'abbrev ε : ℝ := 1/1000000000\nnoncomputable abbrev C : ℝ := 18/31-ε\nnoncomputable abbrev roof := improved.roof\nabbrev finiteTile := improved.tile improved.scorePatch')
    s=s.replace('unfold roof','unfold roof RidgeParameters.Data.roof')
    s=s.replace('simp only [shoulder,max_le_iff,ξ,ε,δ];',
                'simp only [RidgeParameters.Data.shoulder,max_le_iff,'+fdefs+'];')
    s=s.replace('trans (by linarith)','trans (by norm_num ['+fdefs+'])')
    s=s.replace('unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ','RefinedRowGeometry.unitOpen,'+fdefs)
    s=s.replace('unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε',
                'RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,'+fdefs)
    s=s.replace('a,RefinedRowGeometry.a,n','RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,'+fdefs)
    return s


def model():
    L=Q(18,31); e=Q(1,10**9);delta=Q(23,500)
    h=3*L-Q(3,2); H=h+1-3*L/2; start=L-Q(1,2)+2*e-delta
    flat.delta,flat.L,flat.A,flat.B,flat.cap=delta,L,L,L+Q(1,2),(3-L)/2
    flat.h,flat.H,flat.pole,flat.start=h,H,L-e,start
    flat.roof=[(0,start,0,h),(start,start+H-h,1,h-start),(start+H-h,L-H,0,H),(L-H,Q(1,2),-1,L)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mesh',type=int,default=64)
    parser.add_argument('--fine',action='store_true',help='write separately named fine-window modules')
    parser.add_argument('--output-dir',type=Path,default=OUT,help='directory for generated Lean source files')
    args=parser.parse_args()
    if args.mesh<2 or args.mesh%2:
        parser.error('--mesh must be a positive even number of at least two')
    destination=args.output_dir
    destination.mkdir(parents=True,exist_ok=True)
    model()
    polys=flat.polygons(args.mesh)
    parts=[(role,row) for role,p in polys for row in flat.axis_strips(p)]
    mass=sum(flat.area(p) for _,p in polys)
    window_name='RidgeAreaFineWindow' if args.fine else 'RidgeAreaWindow'
    footprint_name='RidgeFootprintFine' if args.fine else 'RidgeFootprint'
    window=flat.window(parts,mass).replace('FlatCornerWindow',window_name)
    body=footprint(parts,flat.roof).replace('RidgeAreaWindow',window_name).replace('RidgeFootprint',footprint_name)
    if args.fine:
        # Compile each tranche of root lemmas separately to keep individual
        # elaboration and reduction memory independent of the total cell count.
        header,body=body.split('private theorem roof0',1)
        body='private theorem roof0'+body
        roof_proofs,rest=body.split('private theorem score0',1)
        all_scores,mapper=('private theorem score0'+rest).split('set_option maxHeartbeats',1)
        import re
        scores=re.split(r'(?=private theorem score\d+ )',all_scores)
        scores=[s.replace('private theorem score','theorem score',1) for s in scores if s.strip()]
        roof_proofs=roof_proofs.replace('private theorem roof','theorem roof')
        # pruned simp arguments for the constant/affine roof branches.
        only='RidgeParameters.Data.shoulder,max_le_iff,RidgeParameters.Data.h,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.improved'
        roof_proofs=roof_proofs.replace('RidgeParameters.Data.shoulder,max_le_iff,'+fdefs,only)
        model_name='RidgeAreaFineModel'
        header=header.replace('namespace '+footprint_name,'namespace '+model_name).replace('import '+window_name+'\n','').replace('open RationalTrapezoidMass RefinedRowGeometry','open RefinedRowGeometry')
        (destination/(model_name+'.lean')).write_text(header+roof_proofs+'\nend\nend '+model_name+'\n',encoding='utf8')
        imports=[]
        for k in range(0,len(scores),48):
            mod=f'RidgeAreaFineScores{k//48}'
            imports.append('import '+mod)
            (destination/(mod+'.lean')).write_text('import '+model_name+'\nnamespace '+model_name+'\nnoncomputable section\n'+
                '\n'.join(scores[k:k+48])+'end\nend '+model_name+'\n',encoding='utf8')
        body='import '+window_name+'\n'+'\n'.join(imports)+'\nnamespace '+footprint_name+'\nopen RationalTrapezoidMass RefinedRowGeometry '+model_name+'\nnoncomputable section\nset_option maxRecDepth 10000\nset_option maxHeartbeats'+mapper
        body=generate_blocks(window,body,destination)
    (destination/(window_name+'.lean')).write_text(window,encoding='utf8')
    (destination/(footprint_name+'.lean')).write_text(body,encoding='utf8')
    u=10**12
    l,r=Q(int(u*mass),u),Q(-int(-u*mass//1),u)
    cl=isqrt((u*u*4*flat.log_enclosure(1/r)[0]/flat.log_enclosure(Q(2))[1]).__floor__())
    cu=1+isqrt((u*u*4*flat.log_enclosure(1/l)[1]/flat.log_enclosure(Q(2))[0]).__floor__())
    print('mesh',args.mesh,'polygons',len(polys),'vertical cells',len(parts),'area',mass,flush=True)
    print('area endpoints, denominator 10^12',int(l*u),int(r*u),'coefficient endpoints',cl,cu,flush=True)


if __name__=='__main__':
    main()
