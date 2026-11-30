set -o pipefail
root="$PWD"
pin=/var/tmp/lefttosolve-lean.rDmxdoCe
cd "$pin/formal"
export ELAN_HOME="$pin/elan" PATH="$pin/elan/bin:$PATH"
bin=$(lake env which lean)
export LEAN_PATH="$pin/phase9modules:$(lake env printenv LEAN_PATH)"
{ "$bin" --version && "$bin" -R "$root/outputs" -o "$pin/phase9modules/SharpFaceDischarge.olean" "$root/outputs/SharpFaceDischarge.lean"; } | tee "$root/work/phase24_sharp_face_lean.log"
