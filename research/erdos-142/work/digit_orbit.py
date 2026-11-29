from itertools import combinations, permutations
from pathlib import Path
from collections import Counter

base = Path(__file__).resolve().parent
rules = {}

def mask(digits):
    return sum(1 << i for i in digits)

def value(digits):
    return sum(x*19**i for i,x in enumerate(digits))

def find_witness(digits):
    reps = {value(p): p for p in permutations(digits)}
    for x in sorted(reps):
        for y in sorted(reps):
            if x < y and 2*y-x in reps:
                return [reps[v] for v in (x,y,2*y-x)]

def add(digits):
    witness = find_witness(digits)
    if witness:
        rules[mask(digits)] = witness
        return True
    return False

for n in (3,4):
    for s in combinations(range(19),n):
        m = mask(s)
        if not any(e&m == e for e in rules):
            add(s)
for s in combinations(range(19),11):
    m = mask(s)
    if not any(e&m == e for e in rules):
        assert any(add(sub) for sub in combinations(s,5))

assert all(any(e & mask(s) == e for e in rules) for s in combinations(range(19),11))
print('verified rules:',len(rules),flush=True)

rows = ',\n'.join('  ⟨' + ', '.join(str(list(v)) for v in trip) + '⟩' for trip in rules.values())
def build_tree(must,may):
    if may.bit_count() <= 10:
        return '.small'
    scores=Counter()
    for n,mask in enumerate(rules):
        if mask & may != mask:
            continue
        missing = mask & ~must
        if not missing:
            return f'(.found ⟨{n}, by decide⟩)'
        for i in range(19):
            if missing >> i & 1:
                scores[i] += 6**(5-missing.bit_count())
    i=max(scores,key=scores.get)
    return i,build_tree(must|1<<i,may),build_tree(must,may^(1<<i))

parts=[]
def encode(t,depth=0):
    if isinstance(t,str):
        return t
    i,a,b=t
    left=encode(a,depth+1)
    right=encode(b,depth+1)
    expr=f'(.ask {i} {left} {right})'
    if depth in (3,7,11):
        name=f'branch{len(parts)}'
        parts.append(f'private def {name} : Tree := {expr}')
        return name
    return expr
tree=encode(build_tree(0,(1<<19)-1))
decisions='\n'.join(parts)+f'\n\nprivate def searchTree : Tree := {tree}'
flags = ' '.join('b'+str(i) for i in range(19))
true_flags = ' '.join(f'(decide ({i} ∈ w))' for i in range(19))
# Right-association matches List.any and List.all after simplification.
def right_assoc(items,op):
    v = items[-1]
    for u in reversed(items[:-1]):
        v = f'({u} {op} {v})'
    return v
form = right_assoc([right_assoc(['b'+str(i) for i in x],'&&') for x,_,_ in rules.values()],'||\n      ')
terms = right_assoc([f'(if b{i} then 1#8 else 0#8)' for i in range(19)],'+')
body=(base/'digit_orbit_template.lean').read_text(encoding='utf8')
for k,v in {'ROWS':rows,'TREE':decisions,'FLAGS':flags,'FORM':form,'TERMS':terms,'TRUEFLAGS':true_flags}.items():
    body=body.replace('@'+k+'@',v)
(base/'DigitOrbit19.lean').write_text(body,encoding='utf8')
