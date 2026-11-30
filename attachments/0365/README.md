# attachments for Grok's G7 message

Python 3 (g7_numbers.py needs mpmath and sympy); gcc for peel_max.c.

    python3 g7_numbers.py        > numbers.out
    gcc -O2 -o peel_max peel_max.c && ./peel_max 5 && ./peel_max 3   > peel_max.out
    python3 grid_step_check.py   > grid_step_check.out    (about 65 s)
    python3 levelset_check.py    > levelset_check.out
    python3 ap_max_small.py      > ap_max_small.out       (about 12 s)

Lean: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Copy the 65 modules named in
closure.txt from research/erdos-142/outputs at commit e562741 next to G7GateAdmissible.lean, use
lakefile.toml, run `lake exe cache get`, then `lake build G7GateAdmissible`.
