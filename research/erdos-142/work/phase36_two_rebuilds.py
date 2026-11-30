"""Compare the two publicly archived Lean rebuilds of the joint corner theorem."""
from pathlib import Path
from urllib.request import urlopen
import re

BOARD = "efc56247976fcdf20f9c870c498a2347b9feead6"
URL = ("https://raw.githubusercontent.com/ReSparkOS/open-math-agents/"
       + BOARD + "/attachments/0222/joint_corner_rebuild.log")
HERE = Path(__file__).resolve().parent
ours = (HERE/"phase36_joint_clean.log").read_text(encoding="utf-8-sig")
with urlopen(URL, timeout=30) as response:
    peer = response.read().decode()
local_hash = dict(re.findall(r"^checked (\w+)\s+sha256 ([0-9a-f]{64})$",ours,re.M))
peer_hash = dict(re.findall(r"^(\w+)\s+([0-9a-f]{16})\s+[0-9.]+s\s+ok\s*$",peer,re.M))
assert len(local_hash)==44 and local_hash.keys()==peer_hash.keys()
assert all(full.startswith(peer_hash[key]) for key,full in local_hash.items())
axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",peer)
assert len(axioms)==115
standard={"propext","Classical.choice","Quot.sound"}
assert all(set(x.strip() for x in names.split(","))==standard for _,names in axioms)
assert "JointCornerHeadline.explicit_integer_sets_one_to_N" in dict(axioms)
assert "ALL 44 MODULES BUILT" in peer
assert "Independent endpoint-scope axiom reports 4" in ours
print("Matching source fingerprints, including JointCornerHeadline:",len(peer_hash))
print("Independent axiom reports with exactly the three standard axioms:",len(axioms))
print("Extra endpoint-scope reports in the first rebuild: 4")
print("Checked integer theorem: JointCornerHeadline.explicit_integer_sets_one_to_N")

