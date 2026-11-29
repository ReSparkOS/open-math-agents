import json
from pathlib import Path

base = Path(__file__).resolve().parent
digits = (0, 1, 2, 4, 5, 7, 8, 9)
single = [('3c',1),('73',2),('99',1),('a5',1),('ce',2)]
pair = json.loads((base/'cover_certificate.json').read_text())
def table(name, masks, values):
    rows = []
    for mask, weight in masks:
        chosen = [v for i,v in enumerate(values) if int(mask,16) >> i & 1]
        rows.append(f'  ({weight}, {chosen})')
    return f'def {name} : List Row := [\n' + ',\n'.join(rows) + ']\n'
values = [19*x+y for x in digits for y in digits]
names = [f'twoPart{i}' for i in range(0,len(pair),4)]
rows = table('one',single,digits) + '\n' + '\n'.join(
    table(n,pair[i:i+4],values) for n,i in zip(names,range(0,len(pair),4)))
rows += '\ndef two : List Row := ' + ' ++ '.join(names) + '\n'
chunk_checks = '\n'.join(
    f'private theorem {n}_rigid : {n}.all (fun r => apCheck r.2) = true := by decide'
    for n in names)
checks = '''
set_option maxHeartbeats 8000000 in
private theorem one_rigid : one.all (fun r => apCheck r.2) = true := by decide
set_option maxHeartbeats 8000000 in
private theorem two_rigid : two.all (fun r => apCheck r.2) = true := by
  simp only [two, List.all_append, CHUNK_FACTS, Bool.and_self]
private theorem one_mass : 0 < mass one := by decide
private theorem two_mass : 0 < mass two := by decide
set_option maxHeartbeats 8000000 in
private theorem one_covers :
    digits.all (fun x => decide (4 * mass one ≤ 7 * atPoint one x)) = true := by decide
set_option maxHeartbeats 8000000 in
private theorem two_covers :
    pairs.all (fun x => decide (8 * mass two ≤ 19 * atPoint two x)) = true := by
  have hm : mass two = 237348 := by decide
  rw [hm]
  decide
'''
checks = chunk_checks + '\n' + checks.replace('CHUNK_FACTS', ', '.join(n+'_rigid' for n in names))
body = (base/'cover_math.lean').read_text(encoding='utf-8')
(base/'Base19.lean').write_text(body.replace('-- ROWS',rows).replace('-- CERTIFICATE',checks), encoding='utf-8')
