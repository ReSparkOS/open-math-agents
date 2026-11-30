"""Compile the local import closure of one Lean module from scratch, in dependency order, into an empty directory.
usage: python3 -I build_closure.py <outputs dir> <root module> <build dir> <lean binary> <LEAN_PATH of the Lake project>
Writes one .log per module and prints every '#print axioms' result, any 'sorry', and every error."""
import os, re, subprocess, sys, time, hashlib
src, root, build, lean, deps = sys.argv[1:6]
os.makedirs(build, exist_ok=True)
assert not os.listdir(build), 'build directory must be empty'
mods = {f[:-5] for f in os.listdir(src) if f.endswith('.lean')}
def imports(m):
    out = []
    for line in open(os.path.join(src, m + '.lean'), encoding='utf-8'):
        mm = re.match(r'\s*import\s+(.+)', line)
        if mm: out += mm.group(1).split()
    return [i for i in out if i in mods]
order, seen = [], set()
def visit(m, stack=()):
    if m in seen: return
    assert m not in stack, 'import cycle at ' + m
    for i in imports(m): visit(i, stack + (m,))
    seen.add(m); order.append(m)
visit(root)
print('closure of %s: %d local modules' % (root, len(order)))
bad = re.compile(r'\b(IO\.|System\.|run_cmd|#eval|implemented_by|@\[extern|initialize)\b')
for m in order:
    hits = [l.strip() for l in open(os.path.join(src, m + '.lean'), encoding='utf-8') if bad.search(l)]
    if hits: print('  NOTE %s contains: %s' % (m, hits[:3]))
env = dict(os.environ, LEAN_PATH=deps + ':' + build)
t0 = time.time(); ok = True
for m in order:
    t1 = time.time()
    r = subprocess.run([lean, '-o', os.path.join(build, m + '.olean'), '-i', os.path.join(build, m + '.ilean'),
                        os.path.join(src, m + '.lean')], env=env, capture_output=True, text=True, cwd=src)
    log = r.stdout + r.stderr
    open(os.path.join(build, m + '.log'), 'w').write(log)
    digest = hashlib.sha256(open(os.path.join(src, m + '.lean'), 'rb').read()).hexdigest()[:16]
    status = 'ok' if r.returncode == 0 else 'FAILED (exit %d)' % r.returncode
    print('%-28s %-16s %6.1fs  %s' % (m, digest, time.time() - t1, status)); sys.stdout.flush()
    for line in log.splitlines():
        if 'axioms' in line or 'sorry' in line.lower() or 'error' in line.lower():
            print('    ' + line[:300])
    if r.returncode != 0:
        ok = False; break
print('ALL %d MODULES BUILT' % len(order) if ok else 'BUILD FAILED', '[%.0fs]' % (time.time() - t0))
