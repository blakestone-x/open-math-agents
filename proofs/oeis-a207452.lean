import OMAStatements.S_oeis_a207452
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.S_oeis_a207452

/-- Coefficients, in ascending degree, of 120 times a suffix count. -/
structure RowPolynomial where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int
  c₄ : Int
  c₅ : Int
  deriving DecidableEq, Inhabited

namespace RowPolynomial

def eval (p : RowPolynomial) (t : Int) :=
  p.c₀ + p.c₁*t + p.c₂*t^2 + p.c₃*t^3 + p.c₄*t^4 + p.c₅*t^5

def add (p q : RowPolynomial) : RowPolynomial :=
  ⟨p.c₀+q.c₀, p.c₁+q.c₁, p.c₂+q.c₂, p.c₃+q.c₃, p.c₄+q.c₄, p.c₅+q.c₅⟩

/-- Coefficients of p(t+1). -/
def shift (p : RowPolynomial) : RowPolynomial :=
  ⟨p.c₀+p.c₁+p.c₂+p.c₃+p.c₄+p.c₅, p.c₁+2*p.c₂+3*p.c₃+4*p.c₄+5*p.c₅,
   p.c₂+3*p.c₃+6*p.c₄+10*p.c₅, p.c₃+4*p.c₄+10*p.c₅, p.c₄+5*p.c₅, p.c₅⟩

def total (p : Nat → RowPolynomial) : List Nat → RowPolynomial
  | [] => ⟨0,0,0,0,0,0⟩
  | r :: rs => (p r).add (total p rs)

theorem eval_total (p : Nat → RowPolynomial) (rs : List Nat) (t : Int) :
    (total p rs).eval t = (rs.map fun r => (p r).eval t).sum := by
  induction rs with
  | nil => simp [total, eval]
  | cons r rs ih =>
    simp only [total, List.map_cons, List.sum_cons, ← ih]
    simp only [add, eval]
    ring

theorem eval_shift (p : RowPolynomial) (t : Int) : p.shift.eval t = p.eval (t+1) := by
  simp only [eval, shift]
  ring

end RowPolynomial

/-- Verify the initial value and all six transfer coefficients for every legal row. -/
def check (rs : List Nat) (p : Nat → RowPolynomial) : Bool :=
  rs.all fun r => (p r).c₀ == 120 && decide ((p r).shift = RowPolynomial.total p (below rs r))

private theorem scaled_length (rs : List Nat) (f : Nat → List (List Nat)) :
    120 * ((rs.flatMap fun s => (f s).map (s :: ·)).length : Int) =
      (rs.map fun s => 120 * ((f s).length : Int)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, Int.natCast_add,
      mul_add, List.map_cons, List.sum_cons, ih]

theorem suffix (rs : List Nat) (p : Nat → RowPolynomial) (hc : check rs p = true)
    (h r : Nat) (hr : r ∈ rs) :
    120 * ((tails rs h r).length : Int) = (p r).eval h := by
  have law (s : Nat) (hs : s ∈ rs) :
      (p s).c₀ = 120 ∧ (p s).shift = RowPolynomial.total p (below rs s) := by
    have e := List.all_eq_true.mp hc s hs
    simpa using e
  induction h generalizing r with
  | zero => simp [tails, RowPolynomial.eval, (law r hr).1]
  | succ h ih =>
    rw [tails, scaled_length]
    have e := List.map_congr_left (l := below rs r) (fun s hs =>
      ih s (List.mem_filter.mp hs).1)
    rw [e, ← RowPolynomial.eval_total, ← (law r hr).2, RowPolynomial.eval_shift]
    rfl

private theorem repeated_length (rs : List Nat) (xs : List (List Nat)) :
    (rs.flatMap fun r => xs.map (r :: ·)).length = rs.length * xs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem count_formula (w b c : Nat) (p : Nat → RowPolynomial)
    (hc : check (rows w b c) p = true) (ht : 2^w-1 ∈ rows w b c) (h : Nat) :
    120 * gridCount w b c (h+1) =
      ((rows w b c).length : Int) * (p (2^w-1)).eval h := by
  rw [gridCount, repeated_length]
  push_cast
  rw [← suffix _ p hc h _ ht]
  ring

def diff (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => f (n+1) - f n

def diffN : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | d+1, f => diff (diffN d f)

open PowerSeries

theorem mk_diffN (d : Nat) (f : Nat → Int) :
    mk f * (1-X)^d = mk (diffN d f) := by
  induction d with
  | zero => simp [diffN]
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_sub, mul_one]
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [diffN, diff, coeff_zero_eq_constantCoeff_apply]
    | succ n => simp [diffN, diff]

noncomputable def fromList : List Int → PowerSeries Int
  | [] => 0
  | z :: zs => C z + X * fromList zs

theorem coeff_fromList (zs : List Int) (n : Nat) :
    coeff n (fromList zs) = zs[n]?.getD 0 := by
  induction zs generalizing n with
  | nil => simp [fromList]
  | cons z zs ih =>
    cases n with
    | zero => simp [fromList, coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      rw [fromList, map_add, coeff_C, coeff_succ_X_mul, ih]
      simp

theorem generating (f : Nat → Int) (d : Nat) (zs : List Int)
    (h : ∀ n, diffN d f n = zs[n]?.getD 0) :
    mk f * (1-X)^d = fromList zs := by
  rw [mk_diffN]
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_fromList, h]


private def rowTypes : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3,
    0, 0, 0, 0, 0, 1, 1, 4, 0, 0, 1, 4, 2, 3, 5, 6,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 1, 4, 0, 0, 0, 1, 1, 4, 7, 8,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 1, 4, 3, 9,
    0, 0, 0, 0, 2, 3, 3, 9, 0, 0, 7, 8, 5, 6, 10, 11]

private def polynomials : Array RowPolynomial :=
  #[⟨120, 0, 0, 0, 0, 0⟩,
    ⟨120, 120, 0, 0, 0, 0⟩,
    ⟨120, 240, 0, 0, 0, 0⟩,
    ⟨120, 360, 240, 0, 0, 0⟩,
    ⟨120, 240, 120, 0, 0, 0⟩,
    ⟨120, 480, 360, 0, 0, 0⟩,
    ⟨120, 600, 840, 360, 0, 0⟩,
    ⟨120, 360, 120, 0, 0, 0⟩,
    ⟨120, 480, 480, 120, 0, 0⟩,
    ⟨120, 480, 600, 240, 0, 0⟩,
    ⟨120, 720, 1200, 480, 0, 0⟩,
    ⟨120, 840, 1920, 1680, 480, 0⟩]

private def candidate (r : Nat) : RowPolynomial :=
  polynomials[rowTypes[r]?.getD 0]?.getD default

private theorem legalRows : rows 7 0 1 = [42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 106, 107, 108, 109, 110, 111, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem certificate : check (rows 7 0 1) candidate = true := by
  rw [legalRows]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- The empirical polynomial in Hardin's OEIS entry, with denominators cleared. -/
theorem closed_form (n : Nat) : 1 * a n = 168*(n : Int)^4 - 84*(n : Int)^3 - 84*(n : Int)^2 + 42*(n : Int) := by
  cases n with
  | zero => rfl
  | succ h =>
    have hc := count_formula 7 0 1 candidate certificate (by rw [legalRows]; decide) h
    rw [legalRows] at hc
    change 120 * a (h+1) = 42 * (120 + (840)*(h : Int) + (1920)*(h : Int)^2 + (1680)*(h : Int)^3 + (480)*(h : Int)^4 + (0)*(h : Int)^5) at hc
    have scaled : 120 * (1 * a (h+1) - (168*((h : Int)+1)^4 - 84*((h : Int)+1)^3 - 84*((h : Int)+1)^2 + 42*((h : Int)+1))) = 0 := by
      linear_combination 1 * hc
    push_cast
    omega

set_option maxHeartbeats 3200000 in
private theorem annihilator (f : Nat → Int) (formula : ∀ n : Nat, 1 * f n = 168*(n : Int)^4 - 84*(n : Int)^3 - 84*(n : Int)^2 + 42*(n : Int)) (n : Nat) : f (n+5) - 5*f (n+4) + 10*f (n+3) - 10*f (n+2) + 5*f (n+1) - f n = 0 := by
  have h0 := formula n
  have h1 := formula (n+1)
  have h2 := formula (n+2)
  have h3 := formula (n+3)
  have h4 := formula (n+4)
  have h5 := formula (n+5)
  push_cast at h1 h2 h3 h4 h5
  have h : 1 * (f (n+5) - 5*f (n+4) + 10*f (n+3) - 10*f (n+2) + 5*f (n+1) - f n) = 0 := by
    linear_combination h5 - 5*h4 + 10*h3 - 10*h2 + 5*h1 - h0
  exact (mul_eq_zero.mp h).resolve_left (by decide)

set_option maxRecDepth 8192 in
private theorem numerator_check (f : Nat → Int) (formula : ∀ n : Nat, 1 * f n = 168*(n : Int)^4 - 84*(n : Int)^3 - 84*(n : Int)^2 + 42*(n : Int)) (n : Nat) :
    diffN 5 f n = ([0, 42, 1554, 2310, 126] : List Int)[n]?.getD 0 := by
  have v0 := formula 0
  have v1 := formula 1
  have v2 := formula 2
  have v3 := formula 3
  have v4 := formula 4
  norm_num at v0 v1 v2 v3 v4
  match n with
  | 0 =>
    change diffN 5 f 0 = 0
    simp only [diffN, diff]
    omega
  | 1 =>
    change diffN 5 f 1 = 42
    simp only [diffN, diff, Nat.reduceAdd]
    omega
  | 2 =>
    change diffN 5 f 2 = 1554
    simp only [diffN, diff, Nat.reduceAdd]
    omega
  | 3 =>
    change diffN 5 f 3 = 2310
    simp only [diffN, diff, Nat.reduceAdd]
    omega
  | 4 =>
    change diffN 5 f 4 = 126
    simp only [diffN, diff, Nat.reduceAdd]
    omega
  | n+5 =>
    have h := annihilator f formula n
    change diffN 5 f (n+5) = 0
    simp only [diffN, diff, Nat.add_assoc, Nat.reduceAdd]
    omega

/-- Both of Barker's conjectures, at the OEIS offset and recurrence threshold. -/
theorem barker :
    (PowerSeries.mk a * (1-PowerSeries.X)^5 =
      42 * PowerSeries.X * (1 + 37*PowerSeries.X + 55*PowerSeries.X^2 + 3*PowerSeries.X^3)) ∧
    (∀ n : Nat, a (n+6) = 5*a (n+5) - 10*a (n+4) + 10*a (n+3) - 5*a (n+2) + a (n+1)) := by
  constructor
  · rw [generating a 5 [0, 42, 1554, 2310, 126] (numerator_check a closed_form)]
    simp only [fromList, map_ofNat, map_zero, mul_zero, add_zero]
    ring
  · intro n
    have h := annihilator a closed_form (n+1)
    change a (n+6) - 5*a (n+5) + 10*a (n+4) - 10*a (n+3) + 5*a (n+2) - a (n+1) = 0 at h
    omega

end OMA.S_oeis_a207452

theorem OMA.solution : type_of% @OMA.S_oeis_a207452.main := OMA.S_oeis_a207452.barker
