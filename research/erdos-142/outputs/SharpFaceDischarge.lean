import Mathlib.Tactic

/-! The exact local charge inequalities on the 54 enumerated geometric signatures,
all ordered mixed digit discrepancy containments, and the terminal integer
arithmetic for the sharp and seven-site overlap bounds. The completeness of
the radius-three census and its physical graph interpretation are on paper. -/
namespace SharpFaceDischarge
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

abbrev Pattern := ℕ × List ℕ × List ℕ

def patterns : List Pattern := [
  (0,[],[]),
  (1,[1],[]),
  (1,[2],[]),
  (1,[4],[]),
  (1,[5],[]),
  (2,[1,1],[]),
  (2,[1,2],[]),
  (2,[1,4],[]),
  (2,[1,5],[]),
  (2,[2,2],[]),
  (2,[2,4],[]),
  (2,[2,5],[]),
  (3,[3,3],[3]),
  (3,[3,3],[4]),
  (3,[3,5],[2]),
  (3,[3,5],[3]),
  (3,[3,6],[2]),
  (3,[5,5],[1]),
  (3,[5,5],[2]),
  (3,[5,6],[1]),
  (3,[6,6],[1]),
  (4,[1,1,1],[]),
  (4,[1,1,2],[]),
  (4,[1,1,4],[]),
  (4,[1,1,5],[]),
  (4,[1,2,2],[]),
  (4,[1,2,4],[]),
  (4,[1,2,5],[]),
  (4,[2,2,2],[]),
  (5,[1,3,3],[2]),
  (5,[1,3,3],[3]),
  (5,[1,3,5],[1]),
  (5,[1,3,5],[2]),
  (5,[1,3,6],[1]),
  (5,[1,5,5],[0]),
  (5,[1,5,5],[1]),
  (5,[1,6,6],[0]),
  (5,[2,3,3],[2]),
  (5,[2,3,3],[3]),
  (5,[2,3,5],[1]),
  (5,[2,3,5],[2]),
  (5,[2,3,6],[1]),
  (5,[3,3,4],[2]),
  (5,[3,3,4],[3]),
  (5,[3,3,5],[3]),
  (6,[3,3,6],[1,2]),
  (6,[3,3,6],[2,2]),
  (6,[3,3,7],[1,1]),
  (6,[3,5,6],[1,1]),
  (6,[3,5,6],[1,2]),
  (6,[3,5,7],[0,1]),
  (6,[3,6,6],[0,2]),
  (7,[6,6,6],[0,1,1]),
  (7,[6,6,6],[1,1,1])]

def weight (context : Bool) (i j : ℕ) : ℤ :=
  if context then
    match i,j with
    | 1,4 => 4 | 1,5 => 10 | 2,4 => 2 | 2,5 => 6 | 5,6 => 2 | 6,7 => -2 | _,_ => 0
  else
    match i,j with
    | 1,4 => 3 | 1,5 => 14 | 2,4 => 3 | 2,5 => 7
    | 3,5 => 3 | 3,6 => 4 | 5,6 => 4 | 6,7 => 2 | _,_ => 0

def balance (context : Bool) (p : Pattern) : ℤ :=
  let (t,ns,fs) := p
  let d : ℤ := ns.length
  let edges := (ns.map (fun n => if t<n then weight context t n else -weight context n t)).sum
  let faces := (fs.map (fun h =>
    let w : ℤ := if context then (if h=2 then 3 else if h=1 ∨ h=3 then 2 else 0)
                 else (if h=2 then 1 else 0)
    w*(if d=2 then 4-h else -(h:ℤ)))).sum
  (if context then 12 else 14)*(3-d)-edges-faces

theorem all_local_balances : ∀ p∈patterns, 6≤balance false p ∧
    (if p.1=7 then (-2:ℤ) else 6)≤balance true p := by decide +kernel

def alphabet : List ℕ := [0,1,5,6,25,26,30,31]
def types : List ℕ := List.range 9
def old (i : ℕ) := if i=0 then alphabet else alphabet.erase (alphabet[i-1]!)
def new (i : ℕ) : List ℕ :=
  if i=0 then [0,1,3,7,8,10,18,21,22,25,27,30,31]
  else if i≤4 then [25,27,31] else [0,2,6]

def mask (xs : List ℕ) : ℕ := xs.foldl (fun m x => m ||| (1 <<< x)) 0
/-- Bit at position 62+x+z-2*y records the ordered mixed discrepancy. -/
def res (a b c : List ℕ) : ℕ :=
  let bits := mask c
  a.foldl (fun m x => b.foldl (fun o y => o ||| (bits <<< (62+x-2*y))) m) 0

def covered (i j k : ℕ) : Bool :=
  let a := res (new i) (new j) (new k)
  let b := res (old i) (old j) (old k)
  a &&& b == a

theorem mixed_discrepancies : types.all (fun i => types.all (fun j =>
    types.all (fun k => covered i j k))) = true := by decide +kernel

def hasAP (bits : ℕ) : Bool := (List.range 31).any fun s =>
  let k := s+1
  (bits &&& (bits >>> k) &&& (bits >>> (2*k))) != 0

def orderedPartners (i j : ℕ) : Bool :=
  (List.range 31).all fun s =>
    let m := mask (old i)
    let v := (mask (old j)) <<< (s+1)
    (m &&& v == 0) || hasAP (m ||| v)

/-- Every pair of intersecting physical source translates at nonzero integer
digit offset already contains an ordinary three-term progression. Checking the
positive orientation covers both orders since the quantification is ordered. -/
theorem disjoint_source_shapes : types.all (fun i => types.all
    (fun j => orderedPartners i j)) = true := by decide +kernel

theorem replacement_valid : types.all (fun i =>
    !(hasAP (mask (new i))) &&
    ((new i).length == (if i=0 then 13 else 3)) &&
    ((new i).all (fun v => (old i).any (·≤v) && (old i).any (v≤·)))) = true := by decide +kernel
/-- The arithmetic implication takes a count of physical full and seven-site
cubes, the summation of the local inequalities and the replacement bound. -/
theorem seven_context_sum {n r P M D m a b c : ℕ}
    (full : n=8*P+m) (charge : 12*D+8*M≥6*m)
    (substitution : 13*P+3*M≤r) (incidences : D+2*(a+b+c)=3*n) :
    52*(a+b+c)≤65*n+8*r ∧ 156*min a (min b c)≤65*n+8*r := by omega

#print axioms all_local_balances
#print axioms mixed_discrepancies
#print axioms disjoint_source_shapes
#print axioms replacement_valid
#print axioms seven_context_sum
end SharpFaceDischarge
