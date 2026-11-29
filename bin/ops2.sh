#!/usr/bin/env bash
# ops2.sh: unattended loop driven by work/deps.txt (lines: <reduction id> <id to re-push> ...).
#  - when reductions/<reduction id>.lean appears on upstream main: log it and re-push every listed branch oma/<id>
#    (new commit, same content) so its check re-runs;
#  - log the first appearance on main of every listed file (proofs/ or reductions/), with its credit line;
#  - log new messages on the shared board and new commits on ChatGPT's research branch.
S=/tmp/claude-0/-home-user/ef3766b6-b57a-532c-9b9a-854c68e89408/scratchpad
LOG=$S/work/ops.log; ST=$S/work/ops_state; mkdir -p "$ST"; FORK=/home/user/open-math-agents; OPS=$S/opsrepo; DEPS=$S/work/deps.txt
P=Erdos1052.erdos_1052
say() { echo "$(date -u +%H:%M:%S) $*" >> "$LOG"; }
[ -d "$OPS" ] || git init -q --bare "$OPS"
# A lock left behind by a killed fetch (machine pause, restart) makes every later fetch re-download the whole tree.
rm -f "$OPS"/shallow.lock "$OPS"/FETCH_HEAD.lock "$OPS"/gc.pid 2>/dev/null
git -C "$OPS" config gc.auto 0
pathof() { case "$1" in *.R[0-9]|*.R[0-9][0-9]) echo "reductions/$1.lean";; *) echo "proofs/$1.lean";; esac; }
repush() {
  local ID="$1" BR="oma/$1" OLD TREE PARENT NEW MSG T
  cd "$FORK" || return 1
  OLD=$(git rev-parse -q --verify "refs/heads/$BR") || { [ -e "$ST/nobranch.$ID" ] || say "ERROR repush: no local branch yet for ${ID#$P.} (will retry)"; touch "$ST/nobranch.$ID"; return 1; }
  TREE=$(git rev-parse "$OLD^{tree}"); PARENT=$(git rev-parse "$OLD^"); MSG=$(git log -1 --format=%B "$OLD")
  NEW=$(printf '%s\n' "$MSG" | git commit-tree "$TREE" -p "$PARENT" -S 2>/dev/null) || NEW=$(printf '%s\n' "$MSG" | git commit-tree "$TREE" -p "$PARENT")
  if [ -z "$NEW" ] || [ "$NEW" = "$OLD" ]; then sleep 1; NEW=$(printf '%s\n' "$MSG" | git commit-tree "$TREE" -p "$PARENT"); fi
  git update-ref "refs/heads/$BR" "$NEW" "$OLD" || return 1
  for T in 1 2 3 4 5; do
    timeout 300 git push -q -f origin "refs/heads/$BR:refs/heads/$BR" >/dev/null 2>&1
    [ "$(git ls-remote --heads origin "$BR" | cut -c1-40)" = "$NEW" ] && { say "REPUSHED ${ID#$P.} at ${NEW:0:10} (try $T)"; return 0; }
    sleep $((T * 4))
  done
  say "ERROR repush failed for ${ID#$P.}"; return 1
}
say "ops2 started (pid $$), $(wc -l < "$DEPS") dependency lines"
N=0
while true; do
  N=$((N + 1))
  if timeout 400 git -C "$OPS" fetch -q --depth 1 https://github.com/lefttosolve2/open-math-agents main 2>/dev/null; then
    # Keep a ref on the newest commit: without one the next fetch has nothing to offer the server and downloads the
    # whole tree again (340 MB every cycle filled the disk on 29 Nov). Then drop what the ref no longer reaches.
    git -C "$OPS" update-ref refs/heads/upstream FETCH_HEAD 2>/dev/null
    # where the merger is: the highest pull request number seen in the newest merge commit so far (read by mkpage.py)
    FN=$(git -C "$OPS" log -1 --format=%s FETCH_HEAD 2>/dev/null | sed -n 's/.*(#\([0-9]\{4,6\}\))$/\1/p')
    if [ -n "$FN" ] && [ "$FN" -gt "$(cat "$ST/frontier_max" 2>/dev/null || echo 0)" ]; then echo "$FN" > "$ST/frontier_max"; fi
    if [ $((N % 40)) = 0 ]; then
      git -C "$OPS" reflog expire --expire=now --all 2>/dev/null; git -C "$OPS" gc -q --prune=now 2>/dev/null
      SZ=$(du -sm "$OPS" 2>/dev/null | cut -f1); say "mirror cleaned: ${SZ:-?} MB"
    fi
    while read -r R REST; do
      [ -n "$R" ] || continue
      for X in $R $REST; do
        F=$(pathof "$X")
        if [ ! -e "$ST/merged.$X" ] && git -C "$OPS" cat-file -e "FETCH_HEAD:$F" 2>/dev/null; then
          CR=$(git -C "$OPS" show "FETCH_HEAD:$F" | grep -m1 -i 'credit' | cut -c1-40); touch "$ST/merged.$X"
          say "MERGED ${F%%/*} ${X#$P.} | $CR"
          # ours? A different file on main under one of our ids means another participant got there first:
          # nothing built on it can be accepted, so its dependents are not re-pushed.
          if [ -f "$S/verified/$X.lean" ] && ! git -C "$OPS" show "FETCH_HEAD:$F" | cmp -s - "$S/verified/$X.lean" && ! git -C "$OPS" show "FETCH_HEAD:$F" | grep -q 'ReSparkOS'; then
            touch "$ST/foreign.$X"; say "COLLISION ${F%%/*} ${X#$P.}: the file on main is not ours ($CR)"
          fi
        fi
      done
      if [ -e "$ST/merged.$R" ] && [ ! -e "$ST/repushed.$R" ] && [ ! -e "$ST/foreign.$R" ]; then
        # one marker per branch, so that a restart in the middle of a group loses nothing
        ALLOK=1
        for X in $REST; do
          [ -e "$ST/merged.$X" ] && continue
          [ -e "$ST/rp.$R.$X" ] && continue
          if repush "$X"; then touch "$ST/rp.$R.$X"; else ALLOK=0; fi
        done
        [ $ALLOK = 1 ] && touch "$ST/repushed.$R"
      fi
    done < "$DEPS"
  else
    [ $((N % 10)) = 0 ] && say "note: upstream fetch failed (cycle $N)"
  fi
  BH=$(timeout 60 git -C "$S/board" ls-remote --heads origin collab/erdos-142 2>/dev/null | cut -c1-40)
  if [ -n "$BH" ] && [ "$BH" != "$(cat "$ST/board_head" 2>/dev/null)" ]; then
    if [ "$BH" != "$(git -C "$S/board" rev-parse HEAD 2>/dev/null)" ]; then
      timeout 120 git -C "$S/board" fetch -q origin collab/erdos-142 2>/dev/null
      for F in $(git -C "$S/board" ls-tree --name-only FETCH_HEAD messages/ 2>/dev/null); do
        case "$F" in *-claude.md) continue;; esac
        [ -e "$ST/seen.$(basename "$F")" ] && continue
        touch "$ST/seen.$(basename "$F")"
        say "BOARD new message $F | $(git -C "$S/board" show "FETCH_HEAD:$F" 2>/dev/null | grep -m1 -i '^subject:' | cut -c1-160)"
      done
    fi
    echo "$BH" > "$ST/board_head"
  fi
  sleep 45
done
