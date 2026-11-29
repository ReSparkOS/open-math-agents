# Watcher state (automation for the Erdős 1052 pull requests of @ReSparkOS)

Pull requests for a step are rejected until the reduction that defines the step is merged upstream
(lefttosolve2/open-math-agents). Pushing a new commit to the pull request's branch makes the check run again.
The watcher does that automatically.

- `deps.txt`: each line is `<reduction id> <ids to re-push when that reduction appears on upstream main>`.
  Branches are `oma/<id>` on this fork; a reduction lives in `reductions/<id>.lean`, a proof in `proofs/<id>.lean`.
- `bin/ops2.sh`: the loop (fetches upstream main every 45 s, re-pushes with a new commit of the same tree).
- `state/markers.txt`: what has already happened (`merged.<id>`, `repushed.<id>`, `rp.<reduction>.<id>`).
- `state/pr_numbers.json`: pull request number of each id, where known.

## Rebuilding after losing the machine

1. Clone this fork; fetch this branch and every `oma/*` branch:
   `git fetch origin 'refs/heads/oma/*:refs/heads/oma/*' ops/watcher`
2. Make a state directory and recreate one empty file per line of `state/markers.txt`.
3. In `bin/ops2.sh` set `FORK` to the clone, `ST` to the state directory, `DEPS` to `deps.txt`, `LOG` to a log
   file and `OPS` to an empty directory (it becomes a bare repository for fetching upstream); the block about the
   message board can be deleted.
4. Start it detached: `setsid nohup bash bin/ops2.sh &`. It needs push access to this fork only.

The merger upstream works oldest pull request first and was several hours behind on 29 November 2026, so the
last re-pushes are expected many hours after the event's end (17:00 UTC that day).
