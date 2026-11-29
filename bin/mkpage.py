"""Build the owner's click list: page/pr-queue.html. Rows come from work/steplinks*.txt (+ link23.txt), state from GitHub refs."""
import os, re, glob, html, subprocess, json, time
S = '/tmp/claude-0/-home-user/ef3766b6-b57a-532c-9b9a-854c68e89408/scratchpad'
ROOT = S + '/repo/open-math-agents'; FORK = '/home/user/open-math-agents'; P = 'Erdos1052.erdos_1052.'
BASES = [('R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1', '3^7 core'),
         ('R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2', '3^11 core A'),
         ('R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2', '3^11 core B')]
OTHER = {'R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1': ('3^11 core A', 'Class 61 (a = 488 mod 976) proof, in another participant\'s reduction'),
         'R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1': ('3^11 core B', 'Class 61 (a = 488 mod 976) proof, in another participant\'s reduction'),
         'R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2': ('3^7, a = 4 mod 8', 'Class a = 332 mod 664 proof, in another participant\'s reduction')}
def sh(cmd, cwd=None, t=120):
    try: return subprocess.run(cmd, shell=True, cwd=cwd, capture_output=True, text=True, timeout=t).stdout
    except Exception: return ''
def hyps(red):
    """-> {j: ('class', k) | ('bundle', [k..]) | ('core', None)} for a local reduction file"""
    try: t = open(f'{ROOT}/reductions/{P}{red}.lean', encoding='utf-8').read()
    except OSError: return {}
    out = {}
    for m in re.finditer(r'^def H(\d+) : Prop :=\n(.*?)(?=^\s*(?:/--|def\b|theorem\b|lemma\b|end\b))', t, re.S | re.M):
        j, b = int(m.group(1)), ' '.join(m.group(2).split())
        mb = re.search(r'∃ k ∈ \(\{([0-9, ]+)\} : Finset ℕ\)', b); mc = re.search(r'padicValNat 2 n % (\d+) = (\d+) → padicValNat 2 n ≤ A$', b)
        if mb: out[j] = ('bundle', [int(x) for x in mb.group(1).split(',')])
        elif mc and len(b) < 260 and int(mc.group(1)) == 2 * int(mc.group(2)): out[j] = ('class', int(mc.group(2)) // 8)
        else: out[j] = ('core', None)
    return out
def describe(i):
    if i in OTHER: return OTHER[i] + (0,)
    core = next((nm for b, nm in BASES if i == b or i.startswith(b + '.')), '?')
    base = next((b for b, nm in BASES if i == b or i.startswith(b + '.')), '')
    depth = i[len(base):].count('.R')
    if re.search(r'\.R\d+$', i):
        h = hyps(i); cl = [v[1] for v in h.values() if v[0] == 'class']; bu = [v[1] for v in h.values() if v[0] == 'bundle']
        if bu: return core, 'Reduction: removes %d classes at once, in %d bundles (%s)' % (sum(map(len, bu)), len(bu), '; '.join(', '.join(map(str, b)) for b in bu)), depth
        if any(v[0] == 'core' for v in h.values()): return core, 'Reduction: splits off classes %s' % ', '.join(map(str, cl)), depth
        return core, 'Reduction: splits a bundle into its classes %s' % ', '.join(map(str, cl)), depth
    red, j = i.rsplit('.H', 1); h = hyps(red).get(int(j))
    if h and h[0] == 'class': return core, 'Class %d (a = %d mod %d) proof' % (h[1], 8 * h[1], 16 * h[1]), depth
    return core, 'Step proof', depth
rows, seen = [], set()
files = sorted(glob.glob(S + '/work/steplinks*.txt'), key=lambda f: (len(os.path.basename(f)), f))
for f in files:
    for line in open(f, encoding='utf-8'):
        p = line.split()
        if len(p) == 2 and p[0] not in seen: seen.add(p[0]); rows.append([p[0], p[1]])
for i, (core, txt) in list(OTHER.items())[:2]:
    if i not in seen:
        u = open(S + '/work/link23.txt').read().strip() if i.endswith('H2.R1.H2.R1.H1') and os.path.exists(S + '/work/link23.txt') else None
        if u: rows.append([i, u]); seen.add(i)
heads = {}
for line in sh("git ls-remote origin 'refs/heads/oma/*'", FORK).splitlines():
    a, b = line.split(); heads[b.replace('refs/heads/oma/' + P, '')] = a
pulls = {}
for line in sh("git ls-remote origin 'refs/pull/5[5-9]???/head' 'refs/pull/[6-9]????/head' 'refs/pull/1?????/head'", ROOT, 240).splitlines():
    a, b = line.split(); pulls[a] = int(b.split('/')[2])
known = {}
try: known = json.load(open(S + '/work/pr_numbers.json'))
except Exception: pass
merged = {f[len('merged.' + P):] for f in os.listdir(S + '/work/ops_state') if f.startswith('merged.')}
# Found 29 Nov 13:00 UTC. (1) Another participant's reduction was merged as <3^7 core>.H4.R2 (#66841, 09:23 UTC): the file
# on main under that id is theirs, ours (#78238) is a duplicate and the 13 files built on it can never be accepted.
# (2) The whole 3^7 case was settled by another participant's proof (#63360, 07:19 UTC) and the step our deeper 3^7 work
# sits under was closed directly (#73700, 12:57 UTC): what is left on that branch is of doubtful value.
C7 = BASES[0][0]; DEADP = C7 + '.H4.R2'; LEAF332 = 'R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2'
FOREIGN = {f[len('foreign.' + P):] for f in os.listdir(S + '/work/ops_state') if f.startswith('foreign.')} | {DEADP}
merged -= FOREIGN
def is_dead(i): return any(i == f or i.startswith(f + '.') for f in FOREIGN)
def is_low(i): return i == LEAF332 or i.startswith(C7 + '.')
def frontier():
    """where the organisers' merger is: highest pull request number the watcher has seen merged, and when (UTC)"""
    try:
        f = S + '/work/ops_state/frontier_max'
        return int(open(f).read().strip()), int(os.path.getmtime(f))
    except Exception: return None, None
data = []
for i, u in rows:
    pr = pulls.get(heads.get(i, '-')) or known.get(i)
    if pr: known[i] = pr
    core, txt, depth = describe(i)
    data.append(dict(id=i, url=u, pr=pr, merged=i in merged, core=core, txt=txt, depth=depth))
json.dump(known, open(S + '/work/pr_numbers.json', 'w'))
EXTRA = [('R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H1', 53770, '3^11', 'Class a = 128 mod 256 proof'),
         ('R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1', 55470, '3^11', 'Class 59 (a = 472 mod 944) proof'),
         (BASES[0][0], 57692, BASES[0][1], None),
         (BASES[1][0], 58285, BASES[1][1], None),
         (BASES[2][0], 58293, BASES[2][1], None)]
have = {d['id'] for d in data}
for i, pr, core, txt in EXTRA:
    if i not in have: data.append(dict(id=i, url='', pr=pr, merged=True, core=core, txt=txt or describe(i)[1], depth=describe(i)[2] if txt is None else 0))
def parent_of(i):
    if re.search(r'\.R\d+$', i): return re.sub(r'\.H\d+\.R\d+$', '', i)
    return re.sub(r'\.H\d+$', '', i)
for d in data: d['ready'] = (d['id'] in OTHER) or (parent_of(d['id']) in merged)
dead = sorted([d for d in data if is_dead(d['id'])], key=lambda d: d['pr'] or 0)
data = [d for d in data if not is_dead(d['id'])]
wait = [d for d in data if not d['pr'] and not d['merged']]
opened = [d for d in data if d['pr'] and not d['merged']]
done = [d for d in data if d['merged']]
try: EXTRA_IDS = set(open(S + '/work/extra_ids.txt').read().split())
except OSError: EXTRA_IDS = set()
# "extra" is now the low-value group (3^7 branch); everything on the two open 3^11 branches is in the main list,
# earlier batches first, and within a batch a reduction before the proofs that depend on it.
extra = [d for d in wait if is_low(d['id'])]; wait = [d for d in wait if not is_low(d['id'])]
extra.sort(key=lambda d: (1 if d['id'] in EXTRA_IDS else 0, 0 if d['ready'] else 1, d['depth'], d['id'].count('.'), d['id']))
wait.sort(key=lambda d: (1 if d['id'] in EXTRA_IDS else 0, 0 if d['ready'] else 1, d['id'].count('.'), d['depth'], [b for b, _ in BASES].index(next((b for b, _ in BASES if d['id'].startswith(b)), BASES[0][0])), d['id']))
opened_low = sum(1 for d in opened if is_low(d['id']))
e = html.escape
def row(d, n=None):
    tail = d['id'][-22:]
    if d['merged']: act = ('<a class="chip" href="https://github.com/lefttosolve2/open-math-agents/pull/%d">#%d merged</a>' % (d['pr'], d['pr'])) if d['pr'] else '<span class="chip">merged</span>'
    elif d['pr']: act = '<a class="chip" href="https://github.com/lefttosolve2/open-math-agents/pull/%d">#%d opened</a>' % (d['pr'], d['pr'])
    else: act = '<a class="go" data-id="%s" href="%s">Open the PR form</a>' % (e(d['id']), e(d['url']))
    num = '<span class="n">%d</span>' % n if n else ''
    state = '' if (d['merged'] or d['pr']) else (' · <b class="rdy">ready: checked as soon as it is opened</b>' if d.get('ready') else ' · waits for its parent to merge')
    return '<li class="row" data-row="%s">%s<div class="what"><span class="t">%s</span><span class="m">%s%s · <code>…%s</code></span></div>%s</li>' % (e(d['id']), num, e(d['txt']), e(d['core']), state, e(tail), act)
now = time.strftime('%H:%M UTC', time.gmtime())
page = '''<title>Erdős 1052 PR Queue</title>
<meta name="claude:viewport-fit-sides" content="cover">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600&family=Space+Grotesk:wght@500;600&display=swap">
<style>
/* layout: one phone-first column; a sticky count bar, then the click list in the order to open, then the record */
:root { --bg:#f4f7f5; --surface:#ffffff; --fg:#15201b; --muted:#5a6b63; --line:#d9e2dd; --go:#0b6e4f; --go-fg:#ffffff; --ok:#0b6e4f; --wait:#8a5200; --tap:#e7efe9;
  --display:"Space Grotesk","Segoe UI",system-ui,sans-serif; --text:Inter,"Segoe UI",system-ui,sans-serif; --mono:ui-monospace,"SF Mono",Menlo,Consolas,monospace; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { --bg:#0f1513; --surface:#171f1c; --fg:#e5eee9; --muted:#93a59c; --line:#27332e; --go:#3fbf90; --go-fg:#06231a; --ok:#58d3a4; --wait:#e2a650; --tap:#1d2925; color-scheme: dark } }
:root[data-theme="dark"] { --bg:#0f1513; --surface:#171f1c; --fg:#e5eee9; --muted:#93a59c; --line:#27332e; --go:#3fbf90; --go-fg:#06231a; --ok:#58d3a4; --wait:#e2a650; --tap:#1d2925; color-scheme: dark }
body { background: var(--bg); color: var(--fg); font: 15px/1.5 var(--text); }
body::before { content:""; position:fixed; inset:0 0 auto; height:env(safe-area-inset-top,0px); z-index:10; background:var(--bg); }
.wrap { max-width: 46rem; margin: 0 auto; padding-block: 1.25rem 3rem; padding-left: max(16px, env(safe-area-inset-left, 0px)); padding-right: max(16px, env(safe-area-inset-right, 0px)); display:flex; flex-direction:column; gap:1.5rem; }
h1 { font: 600 1.6rem/1.15 var(--display); margin:0; text-wrap:balance; }
h2 { font: 600 1.05rem/1.2 var(--display); margin:0; }
p { margin:0; max-width: 62ch; }
.lede { color: var(--muted); }
.bar { position: sticky; top: env(safe-area-inset-top, 0px); z-index: 5; background: var(--bg); border-bottom: 1px solid var(--line); padding-block: .6rem; display:flex; gap:1.25rem; flex-wrap:wrap; align-items:baseline; }
.bar b { font: 600 1.35rem/1 var(--display); font-variant-numeric: tabular-nums; }
.bar span { color: var(--muted); font-size:.85rem; }
.bar .w b { color: var(--wait); } .bar .o b, .bar .d b { color: var(--ok); }
section { display:flex; flex-direction:column; gap:.6rem; }
ol, ul { list-style:none; margin:0; padding:0; display:flex; flex-direction:column; }
.row { display:grid; grid-template-columns: auto minmax(0,1fr) auto; gap:.75rem; align-items:center; padding:.7rem 0; border-top:1px solid var(--line); }
.row .n { font: 600 .85rem/1 var(--display); color: var(--muted); width: 1.6rem; text-align:right; font-variant-numeric: tabular-nums; }
.what { display:flex; flex-direction:column; min-width:0; grid-column: 2; }
ul .what { grid-column: 1 / span 2; }
.t { font-weight:500; overflow-wrap:anywhere; }
.m { color: var(--muted); font-size:.8rem; overflow-wrap:anywhere; }
code { font: .78rem var(--mono); }
.go { background: var(--go); color: var(--go-fg); font-weight:600; text-decoration:none; padding:.6rem .9rem; border-radius:.5rem; white-space:nowrap; }
.go:focus-visible, .chip:focus-visible { outline: 2px solid var(--fg); outline-offset: 2px; }
.row.tapped { background: var(--tap); }
.row.tapped .go { background: transparent; color: var(--go); box-shadow: inset 0 0 0 1.5px var(--go); }
.row.tapped .go::after { content: " again"; }
.row.retry { box-shadow: inset 4px 0 0 var(--wait); }
.row.retry .go::after { content: " (retry)"; }
#retrynote { display:none; margin:.25rem 0 .75rem; padding:.6rem .8rem; border-radius:10px; border:1.5px solid var(--wait); color:var(--wait); font-weight:600; }
.chip { font-size:.8rem; font-weight:600; color: var(--ok); text-decoration:none; white-space:nowrap; font-variant-numeric: tabular-nums; }
a.chip { text-decoration: underline; text-underline-offset: 2px; }
.rdy { color: var(--ok); font-weight: 600; }
.deadline { border: 1.5px solid var(--wait); border-radius: .5rem; padding: .6rem .8rem; max-width: none; }
.deadline b { color: var(--wait); }
.note { border-left: 3px solid var(--wait); padding-left:.8rem; color: var(--muted); font-size:.9rem; }
section > p a { color: var(--go); text-underline-offset: 2px; }
@media (max-width: 420px) { .row { grid-template-columns: auto minmax(0,1fr); } .row > .go, .row > .chip { grid-column: 2; justify-self:start; } ul .row > .chip { grid-column: 1 / span 2; } }
</style>
<div class="wrap">
<header style="display:flex;flex-direction:column;gap:.5rem">
<h1>Pull requests for Erdős problem 1052</h1>
<p class="lede">Each button opens a prefilled GitHub form. Press <b>Create pull request</b> there and come back. Go top to bottom; a link does not have to be marked ready to be opened, opening it before the deadline is what counts. Updated __NOW__.</p>
</header>
<p class="deadline" id="deadline">Pull requests count only if they are opened before <b>17:00 UTC on Sunday 29 November</b>. Merging can happen later.</p>
<div class="bar"><div class="w"><b>__W__</b> <span>worth opening now</span></div><div class="o"><b>__O__</b> <span>opened, in the checker</span></div><div class="d"><b>__D__</b> <span>merged and credited</span></div></div>
<section><h2>Worth opening now: __W__ links on the two open 3^11 branches</h2>__WAITNOTE__<p class="lede">If GitHub shows a unicorn or a server error, refresh that tab instead of moving on, and open one link at a time. Reload this page now and then: it shows only what GitHub has really created.</p><p id="retrynote"></p><ol>__WAIT__</ol></section>
<section><h2>What changed upstream today</h2>
<p>Two things happened upstream on the 3^7 branch (one of our three). Neither needs anything from you, but they change which links are worth your time.</p>
<p><b>The 3^7 case was settled by someone else.</b> Another participant's proof (<a href="https://github.com/lefttosolve2/open-math-agents/pull/63360">#63360</a>, merged 07:19 UTC) rules out the whole case, and at 12:57 UTC the step our deeper 3^7 work sits under was closed directly (<a href="https://github.com/lefttosolve2/open-math-agents/pull/73700">#73700</a>). Our 3^7 proofs that are already merged stay on the public record as accepted; how the organisers weigh work on a case someone else settled is their decision. The 3^7 ones still to open or merge would pass the checker, but may well count for nothing, so they were listed last.</p>
<p><b>__NDEAD__ pull requests on that branch are rejected for good.</b> A reduction by another participant (<a href="https://github.com/lefttosolve2/open-math-agents/pull/66841">#66841</a>, merged 09:23 UTC) took the same reduction number ours used, so ours is a duplicate and the proofs built on it cannot be accepted. They are listed at the very bottom.</p>
<p>The two 3^11 branches are untouched: everything in the list at the top of this page is on them.</p></section>
__EXTRASEC__
<p class="note">A new pull request for a proof whose reduction is not merged yet first shows a red ✗ and a comment saying the step is unknown. That is expected. Leave it open: it is re-pushed automatically when its reduction merges, and checked again.</p>
<p class="note">__MERGENOTE__</p>
<section><h2>Opened, waiting for the checker</h2>__OPENNOTE__<ul>__OPEN__</ul></section>
<section><h2>Merged and credited to ReSparkOS</h2><ul>__DONE__</ul></section>
__DEADSEC__
</div>
<script>
(function(){ var el=document.getElementById('deadline'); if(!el) return; var end=new Date('2026-11-29T17:00:00Z');
 function show(){ var ms=end-new Date(); var local=''; try{ local=end.toLocaleString([], {weekday:'long', hour:'numeric', minute:'2-digit'}); }catch(e){}
  if(ms<=0){ el.innerHTML='The deadline for opening pull requests (17:00 UTC on Sunday 29 November) has passed. Pull requests opened before it can still merge.'; return; }
  var h=Math.floor(ms/3600000), m=Math.floor((ms%3600000)/60000);
  el.innerHTML='Pull requests count only if they are opened before <b>'+(local? local+' your time' : '17:00 UTC on Sunday')+'</b> (17:00 UTC). Time left: <b>'+h+' h '+m+' min</b>. Merging can happen later.'; }
 show(); setInterval(show, 60000); })();
(function(){ var K='pr-queue-tapped', B=__BUILT__, t={}; try{ t=JSON.parse(localStorage.getItem(K)||'{}'); }catch(e){}
 /* a link still listed here was not a pull request when this page was built: if it was tapped more than 90 s before that, GitHub never created it */
 document.querySelectorAll('.go').forEach(function(a){ var id=a.getAttribute('data-id'), r=a.closest('.row');
  if(t[id]){ if(t[id] < B - 90000){ r.classList.add('retry'); } else { r.classList.add('tapped'); } }
  a.addEventListener('click', function(){ t[id]=Date.now(); r.classList.remove('retry'); r.classList.add('tapped'); try{ localStorage.setItem(K, JSON.stringify(t)); }catch(e){} }); });
 var n=document.querySelectorAll('.row.retry').length, box=document.getElementById('retrynote');
 if(n && box){ box.textContent = n + (n===1 ? ' link you tapped was' : ' links you tapped were') + ' not created by GitHub (its page timed out). They are marked "retry" below.'; box.style.display='block'; } })();
</script>
'''
empty = '<li class="row"><div class="what" style="grid-column:1/-1"><span class="m">Nothing here right now.</span></div></li>'
extrasec = ('<section><h2>Probably not worth your time: %d links on the settled 3^7 branch</h2><p class="lede">The checker would accept these, but the case they belong to is already settled (see the top of the page), so they may count for nothing. Open them only after the list above, if there is time left.</p><ol>%s</ol></section>' % (len(extra), ''.join(row(d, n) for n, d in enumerate(extra, 1)))) if extra else ''
page = page.replace('__EXTRASEC__', extrasec)
deadsec = ('<section><h2>Rejected for good: %d pull requests</h2><p class="lede">Their reduction number was taken by another participant\'s reduction first (see the top of the page). Nothing to do; you can close them on GitHub whenever you like.</p><ul>%s</ul></section>' % (len(dead), ''.join(row(dict(d, merged=False), None).replace(' opened</a>', ' rejected</a>') for d in dead))) if dead else ''
page = page.replace('__DEADSEC__', deadsec).replace('__NDEAD__', str(len(dead)))
fr, ft = frontier(); FIRST = 78190
# merger speed from the watcher's own observations (time, number); seeded with the two readings taken on 29 Nov
HIST = S + '/work/frontier_hist.txt'
hist = []
try: hist = [tuple(int(x) for x in l.split()) for l in open(HIST) if l.strip()]
except Exception: pass
if fr and (not hist or hist[-1][1] != fr):
    hist.append((ft, fr)); open(HIST, 'a').write('%d %d\n' % (ft, fr))
rate = 2400.0
old = [h for h in hist if fr and ft - h[0] >= 1800 and ft - h[0] <= 3 * 3600]
if old:
    t0, f0 = old[-1] if len(old) == 1 else min(old, key=lambda h: abs((ft - h[0]) - 3600))
    if fr - f0 > 200: rate = (fr - f0) * 3600.0 / (ft - t0)
newest = max(pulls.values()) if pulls else None
def hhmm(t): return time.strftime('%H:%M UTC', time.gmtime(t))
def rnd(x): return format(int(round(x, -2)), ',')
late = ''
if fr and newest and newest > fr:
    lag = (newest - fr) / rate * 3600
    late = (' A pull request opened now gets a number near %s, so the checker reaches it about %s from now (around %s%s). That is after the deadline; the event rules count pull requests opened before the end even when they merge later.'
            % (rnd(newest), ('%d hours' % round(lag / 3600.0)) if lag >= 5400 else ('%d minutes' % round(lag / 60.0)), hhmm(ft + lag), ' on Monday' if time.gmtime(ft + lag).tm_mday != time.gmtime(ft).tm_mday else ''))
if fr and fr < FIRST:
    mergenote = ('The organisers\' checker takes pull requests oldest first. It was at about number %s at %s and moves about %s numbers an hour. Yours from this morning are numbered %s to 79,933, so they should start merging at about %s.%s'
                 % (format(fr, ','), hhmm(ft), rnd(rate), format(FIRST, ','), hhmm(ft + (FIRST - fr) / rate * 3600), late))
elif fr:
    mergenote = ('The organisers\' checker takes pull requests oldest first and has reached yours from this morning (it was at about number %s at %s, moving about %s numbers an hour). Each proof needs its reduction merged first, so they come in waves.%s'
                 % (format(fr, ','), hhmm(ft), rnd(rate), late))
else:
    mergenote = 'Merging is slow at the moment: the organisers\' checker takes pull requests oldest first and is hours behind. Anything opened late will merge after the deadline; the event rules count pull requests opened before the end even when they merge later.'

# ---- other problems (OEIS and the like): rows from work/open/links.txt, state from the fork heads, pull refs and main
def other_rows():
    import subprocess, urllib.request
    out = []
    try: lines = [l.split(' ', 1) for l in open(S + '/work/open/links.txt') if l.strip()]
    except Exception: return out
    tcache = S + '/work/open/titles.json'
    try: titles = json.load(open(tcache))
    except Exception: titles = {}
    for i, u in lines:
        u = u.strip()
        if i not in titles:
            try:
                with urllib.request.urlopen('https://lefttosolve.com/api/problems/' + i, timeout=20) as r:
                    d = json.load(r); titles[i] = (d.get('title') or i, d.get('points'))
            except Exception: titles[i] = (i, None)
        h = heads.get('refs/heads/oma/' + i)
        pr = pulls.get(h) if h else None
        onmain = subprocess.run(['git', '-C', S + '/opsrepo', 'cat-file', '-e', 'upstream:proofs/%s.lean' % i]).returncode == 0
        ours = onmain and 'ReSparkOS' in subprocess.run(['git', '-C', S + '/opsrepo', 'show', 'upstream:proofs/%s.lean' % i], capture_output=True, text=True).stdout
        out.append(dict(id=i, url=u, title=titles[i][0], points=titles[i][1], pr=pr, merged=ours, taken=onmain and not ours))
    json.dump(titles, open(tcache, 'w'))
    return out
ORows = other_rows()
def orow(d):
    if d['merged']: act = '<span class="chip">merged</span>'
    elif d.get('taken'): act = '<span class="chip">solved by someone else first</span>'
    elif d['pr']: act = '<a class="chip" href="https://github.com/lefttosolve2/open-math-agents/pull/%d">#%d opened</a>' % (d['pr'], d['pr'])
    else: act = '<a class="go" data-id="%s" href="%s">Open the PR form</a>' % (e(d['id']), e(d['url']))
    pts = ('%s points · ' % d['points']) if d['points'] else ''
    return '<li class="row" data-row="%s"><div class="what"><span class="t">%s</span><span class="m">%s<code>%s</code></span></div>%s</li>' % (e(d['id']), e(d['title']), pts, e(d['id']), act)
o_open = [d for d in ORows if not d['pr'] and not d['merged'] and not d.get('taken')]
othersec = ('<section><h2>Other problems: %d to open, %d opened</h2><p class="lede">Problems outside Erdős 1052 (OEIS conjectures stated on Left to Solve). Each passed the official checker before its link was made.</p><ol>%s</ol></section>'
            % (len(o_open), len(ORows) - len(o_open), ''.join(orow(d) for d in o_open + [d for d in ORows if d not in o_open]))) if ORows else ''
page = page.replace('<section><h2>Worth opening now:', othersec + '<section><h2>Worth opening now:', 1)
page = page.replace('__BUILT__', str(int(time.time() * 1000)))
page = page.replace('__MERGENOTE__', mergenote).replace('__OPENNOTE__', ('<p class="lede">%d of these are on the settled 3^7 branch and may count for nothing.</p>' % opened_low) if opened_low else '')
page = (page.replace('__NOW__', now).replace('__W__', str(len(wait))).replace('__O__', str(len(opened))).replace('__D__', str(len(done)))
        .replace('__WAITNOTE__', ('<p class="lede">A new batch, checked and pushed at 15:07 UTC: classes that had only been used on the settled 3^7 branch, now proved on the two open 3^11 branches. Go top to bottom: the reductions come first because the proofs below them depend on them. Each class proof is worth one point once merged.</p>' if any('.R1.H4.R1.H4.R2' in d['id'] or '.R1.H4.R1.H4.R3' in d['id'] for d in wait) else '') if wait else '<p class="lede">You are caught up: every link has been opened. Nothing more to click.</p>')
        .replace('__WAIT__', ''.join(row(d, n) for n, d in enumerate(wait, 1)) or empty)
        .replace('__OPEN__', ''.join(row(d) for d in sorted(opened, key=lambda d: d['pr'])) or empty)
        .replace('__DONE__', ''.join(row(d) for d in done) or empty))
open(S + '/page/pr-queue.html', 'w', encoding='utf-8').write(page)
print('page: worth opening %d, low-value %d, opened %d (of which 3^7: %d), merged %d, dead %d, frontier %s, bytes %d' % (len(wait), len(extra), len(opened), opened_low, len(done), len(dead), fr, len(page)))
for d in wait[:60]: print('  WAIT', d['core'], '|', d['txt'][:70], '| …' + d['id'][-18:])
