# Watcher state (automation for the Erdős 1052 pull requests)

`deps.txt`: each line is `<reduction id> <ids to re-push when that reduction appears on upstream main>`.
`bin/ops2.sh`: the loop that does it (expects the fork clone with branches `oma/<id>`).
`state/markers.txt`: which merges and re-pushes have already happened (`merged.<id>`, `repushed.<id>`, `rp.<reduction>.<id>`).
To rebuild after losing the machine: clone the fork, fetch the `oma/*` branches named in `deps.txt`, recreate the
marker files in an empty state directory, and start `bin/ops2.sh` with its paths adjusted.
