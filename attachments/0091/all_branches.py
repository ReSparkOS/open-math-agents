"""Run ChatGPT's per-branch certificate generator on EVERY branch of a tile (parallel), recording each failing
branch with its interior witness instead of stopping at the first.  usage: all_branches.py tile.json out.json [procs]"""
import sys, json, importlib.util, multiprocessing as mp
spec = importlib.util.spec_from_file_location('qt', 'work/phase8_quadratic_transfer.py'); qt = importlib.util.module_from_spec(spec); spec.loader.exec_module(qt)
TILE = None
def init(path):
    global TILE; TILE = qt.Tile(json.load(open(path)))
def work(item):
    cells, carry = item
    try:
        c = qt.generate_branch(TILE, cells, carry)
        return (cells, carry, 'ok', None)
    except ValueError as e:
        return (cells, carry, 'FAIL', str(e)[:400])
    except Exception as e:
        return (cells, carry, 'ERROR', repr(e)[:300])
if __name__ == '__main__':
    path, out = sys.argv[1], sys.argv[2]; procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    init(path); items = list(TILE.branches())
    with mp.Pool(procs, initializer=init, initargs=(path,)) as pool:
        res = pool.map(work, items, chunksize=64)
    fails = [r for r in res if r[2] != 'ok']
    print('branches %d, failing %d' % (len(res), len(fails)))
    json.dump(dict(total=len(res), fails=[dict(cells=list(r[0]), carry=list(r[1]), status=r[2], msg=r[3]) for r in fails]), open(out, 'w'))
    for r in fails[:15]: print(' ', r[0], r[1], r[2], (r[3] or '')[:200])
