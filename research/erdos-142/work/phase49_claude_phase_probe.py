"""Independent integer recount and conditional mod-three permutation reference."""

import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess


COMMIT="a19ef687169da28c521c73e73d1ff788ce343bef"
OBJECT=COMMIT+":attachments/0280/population.txt"
REPORTED={8:6,10:9,12:13,14:17,16:22,18:26,20:31,24:40,30:57,36:78,40:93,50:128,60:165}


def probability(classes, totals):
    """Sampling without replacement within each named class, independently across classes."""
    hits=F(0)
    for values in product(range(3),repeat=len(classes)):
        if sum(values)%3!=1:
            continue
        weight=F(1)
        drawn=Counter()
        num=Counter()
        for role,v in zip(classes,values):
            weight*=F(totals[role][v]-num[role,v],sum(totals[role])-drawn[role])
            drawn[role]+=1
            num[role,v]+=1
        hits+=weight
    return hits


def counts(seq):
    units=set()
    masks=[[],[]]
    hits=[0,0]
    for x in range(len(seq)):
        for z in range(x+2,len(seq),2):
            y=(x+z)//2
            diff=seq[x]+seq[z]-2*seq[y]
            assert diff!=0, (len(seq),x,y,z)
            if diff==1:
                units.add((x,y,z))
            else:
                j=int((y-x)%3==0)
                masks[j].append((x,y,z))
                hits[j]+=diff%3==1
    assert len(units)+sum(map(len,masks))==(len(seq)-1)**2//4
    return frozenset(units),masks,hits


def expectations(seq,masks):
    totals=[tuple(sum(v%3==value for v in seq[r::3]) for value in range(3))
            for r in range(3)]
    cross=probability((0,1,2),totals)
    same=F(0)
    for role,mult in Counter(x%3 for x,y,z in masks[1]).items():
        same+=mult*probability((role,role,role),totals)
    return cross*len(masks[0]),same


def display(val):
    return '--' if val is None else f'{100*float(val):.1f}'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path,nargs='?',help='optional copy of attachments/0280/population.txt')
    parser.add_argument('--each',action='store_true',help='exact observed and expected counts for every top-scoring sequence')
    args=parser.parse_args()
    if args.source:
        src=args.source.read_text(encoding='utf-8')
    else:
        repo=Path(__file__).resolve().parent/'open-math-agents'
        src=subprocess.check_output(['git','-C',str(repo),'show',OBJECT],text=True)
    lines=[(i,tuple(map(int,line.split()))) for i,line in enumerate(src.splitlines(),1) if line.strip()]
    assert len(lines)==len({seq for _,seq in lines})==106
    entries=defaultdict(list)
    for line,seq in lines:
        units,masks,hits=counts(seq)
        entries[len(seq)].append((line,seq,units,masks,hits))
    assert set(entries)==set(REPORTED)
    signs=[Counter(),Counter()]
    unmasked=[]
    print('Fixed original nonunit masks; null permutes values within each index residue mod 3.')
    print('m  best  top/all   first top line: cross obs/exp %; same obs/exp %; tied winners: cross/same excess range in percentage points')
    for n,entries_n in sorted(entries.items()):
        assert len({u for _,_,u,_,_ in entries_n})==len(entries_n)
        best=max(len(u) for _,_,u,_,_ in entries_n)
        assert best==REPORTED[n]
        leaders=[e for e in entries_n if len(e[2])==best]
        excess=[[],[]]
        first=None
        for line,seq,units,masks,hits in leaders:
            E=expectations(seq,masks)
            fractions=[]
            for j in range(2):
                size=len(masks[j])
                x,y=(F(hits[j],size),E[j]/size) if size else (None,None)
                fractions.append((x,y))
                if x is not None:
                    excess[j].append(x-y)
                    signs[j]['below' if x<y else 'above' if x>y else 'equal']+=1
                else:
                    signs[j]['empty']+=1
            if first is None:
                first=(line,'; '.join('/'.join(display(v) for v in pair) for pair in fractions))
            if args.each:
                print('  line',line,'counts/expected/mask sizes:',
                      ' / '.join(f'{hits[j]}, {E[j]}, {len(masks[j])}' for j in range(2)))
            if n in (30,40,60):
                all_masks=[list(mask) for mask in masks]
                all_hits=list(hits)
                for x,y,z in units:
                    j=int((y-x)%3==0)
                    all_masks[j].append((x,y,z))
                    all_hits[j]+=1
                Eall=expectations(seq,all_masks)
                rates='; '.join(f'{display(F(all_hits[j],len(all_masks[j])))}/{display(Eall[j]/len(all_masks[j]))}'
                                for j in range(2))
                unmasked.append((n,line,rates))
                if n==40:
                    scores={(a,b,c):sum((a*i*i+b*i+c-v)%3==0 for i,v in enumerate(seq))
                            for a,b,c in product(range(3),repeat=3)}
                    fit=max(scores.values())
                    best_fits=[p for p,value in scores.items() if value==fit]
                    print(f'  line {line}: best mod-3 quadratic fit {fit}/{n}, coefficients (a,b,c)={best_fits}')
        ranges='; '.join('--' if not vals else f'{display(min(vals))}..{display(max(vals))}' for vals in excess)
        print(f'{n:2} {best:4} {len(leaders):2}/{len(entries_n):<2} line {first[0]:3}: {first[1]}; {ranges}')
    for name,stats in zip(('cross','same'),signs):
        print('Fixed-nonunit-mask leader totals', name, ', '.join(f'{key}={stats[key]}' for key in ('below','equal','above','empty')))
    print('All geometric triples including true units: cross obs/exp %; same obs/exp %')
    for n,line,rates in unmasked:
        print(f'{n:2} line {line}: {rates}')


if __name__=='__main__':
    main()
