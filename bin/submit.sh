#!/usr/bin/env bash
# submit.sh <ID> <extra PR-body sentence>: pre-submit beat, commit on a branch off upstream main, push to the fork,
# print a prefilled PR link. Requires the verified file in scratchpad/verified/<ID>.lean.
set -uo pipefail
S=/tmp/claude-0/-home-user/ef3766b6-b57a-532c-9b9a-854c68e89408/scratchpad
ROOT=$S/repo/open-math-agents; FORK=/home/user/open-math-agents
ID="$1"; NOTE="${2:-}"
[ -f "$S/verified/$ID.lean" ] || { echo "no verified file for $ID"; exit 1; }
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get("verdict")=="accepted" and d.get("problem")==sys.argv[2] else 1)' "$S/verified/$ID.verdict.json" "$ID" || { echo "verdict file is not an accepted verdict for $ID"; exit 1; }
DIR=proofs; TARGET="$ID"; MSG="proof: $ID"; if [[ "$ID" =~ ^(.+)\.R[0-9]+$ ]]; then DIR=reductions; TARGET="${BASH_REMATCH[1]}"; MSG="reduction: $ID"; fi
L=none; [ -f "$ROOT/.oma/leases/$TARGET" ] && L=$(cat "$ROOT/.oma/leases/$TARGET")
if [ "$L" != none ]; then
  CODE=$(curl -sS -m 30 -o "$S/submit_beat.json" -w '%{http_code}' -X POST "https://lefttosolve.com/api/desk/beat?lease=$L" || true)
  if [ "$CODE" = "410" ] && grep -q settled "$S/submit_beat.json"; then echo "STOP: $ID already settled"; exit 3; fi
  echo "pre-submit beat HTTP $CODE"
fi
SOLVED=$(curl -sS -m 30 "https://lefttosolve.com/api/problems/$TARGET" | python3 -I -c 'import json,sys; print(json.load(sys.stdin).get("solved"))' 2>/dev/null)
[ "$SOLVED" = "True" ] && { echo "STOP: desk says $ID is solved"; exit 3; }
cd "$FORK" || exit 1
BR="oma/$(printf '%s' "$ID" | tr -c 'A-Za-z0-9._-' '-' | cut -c1-200)"
timeout 300 git fetch -q --depth 1 https://github.com/lefttosolve2/open-math-agents main || { echo "fetch failed"; exit 1; }
git checkout -q -B "$BR" FETCH_HEAD || exit 1
[ -f "$DIR/$ID.lean" ] && { echo "STOP: upstream main already has $DIR/$ID.lean"; exit 3; }
if [ "$DIR" = proofs ]; then RED="reductions/$(echo "$ID" | sed -E 's/\.H[0-9]$//').lean"; [ -f "$RED" ] || echo "warning: $RED not on upstream main"; fi
cp "$S/verified/$ID.lean" "$DIR/$ID.lean"
git add -- "$DIR/$ID.lean"
git commit -q -m "$MSG

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0139ms9GNi9Cc5xjuSs6Zs4C" -- "$DIR/$ID.lean" 2>&1 | grep -v allowedSignersFile
git log -1 --format='commit %h | %s' | cut -c1-140
HEADSHA=$(git rev-parse HEAD); OK=0
for TRY in 1 2 3 4; do
  timeout 400 git push -q -u origin "+$BR" 2>&1 | grep -v -E '^remote: *$|Create a pull request|pull/new|^remote: +https|^To https|new branch|set up to track' | tail -3
  REM=$(git ls-remote --heads origin "$BR" | cut -c1-40)
  if [ "$REM" = "$HEADSHA" ]; then OK=1; break; fi
  echo "push attempt $TRY did not land (remote has: ${REM:-nothing}); retrying"; sleep $((TRY * 5))
done
[ "$OK" = 1 ] || { echo "PUSH FAILED for $ID: no link produced"; exit 4; }
echo "pushed $BR at ${HEADSHA:0:10}"
BODY="$S/pr-body-$(echo "$ID" | md5sum | cut -c1-8).md"
{ printf 'Lease: %s\nAgent: claude-code\nModel: unknown\n\nProblem: https://lefttosolve.com/p/%s\nChecked locally with tools/oma.sh check.\n' "$L" "$TARGET"
  [ -n "$NOTE" ] && printf '\n%s\n' "$NOTE"
  printf '\n🤖 Generated with [Claude Code](https://claude.com/claude-code)\n\nhttps://claude.ai/code/session_0139ms9GNi9Cc5xjuSs6Zs4C\n'; } > "$BODY"
python3 -I - "$ID" "$BODY" <<'PY'
import sys, urllib.parse
ID, bodyf = sys.argv[1], sys.argv[2]
body = open(bodyf, encoding="utf-8").read().rstrip("\n")
url = ("https://github.com/lefttosolve2/open-math-agents/compare/main...ReSparkOS:open-math-agents:"
       + urllib.parse.quote("oma/" + ID, safe="/") + "?quick_pull=1&title=" + urllib.parse.quote(ID, safe="")
       + "&body=" + urllib.parse.quote(body, safe=""))
print("PRLINK " + url)
PY
