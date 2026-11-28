import OMAStatements.S_oeis_a289107
import Mathlib.Data.Nat.Fib.Basic

/-!
The Fibonacci formula is equivalent to Colin Barker's numerical formula in OEIS A289107. Here it is derived for the literal binary word.
-/

namespace OMA.S_oeis_a289107

/-- Vertices describe the information needed at a cut between two blocks. -/
inductive Vertex | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq

inductive Tile | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 | t9 | t10 | t11

def guardBits : Vertex → List Bool
  | .v0 => []
  | .v1 => [false]
  | .v2 => []
  | .v3 => [false]
  | .v4 => [true]

def lead : Vertex → Bool
  | .v0 => false
  | .v1 => false
  | .v2 => false
  | .v3 => false
  | .v4 => true

def advance : Vertex → Vertex
  | .v0 => .v0
  | .v1 => .v3
  | .v2 => .v2
  | .v3 => .v4
  | .v4 => .v1

def src : Tile → Vertex
  | .t0 => .v0
  | .t1 => .v1
  | .t2 => .v1
  | .t3 => .v3
  | .t4 => .v3
  | .t5 => .v3
  | .t6 => .v4
  | .t7 => .v1
  | .t8 => .v1
  | .t9 => .v4
  | .t10 => .v4
  | .t11 => .v1

def dst : Tile → Vertex
  | .t0 => .v1
  | .t1 => .v1
  | .t2 => .v3
  | .t3 => .v1
  | .t4 => .v3
  | .t5 => .v2
  | .t6 => .v3
  | .t7 => .v4
  | .t8 => .v2
  | .t9 => .v2
  | .t10 => .v4
  | .t11 => .v2

def bodyBits : Tile → List Bool
  | .t0 => [false, true, false]
  | .t1 => [false]
  | .t2 => [false]
  | .t3 => [true]
  | .t4 => [true]
  | .t5 => [true, false]
  | .t6 => [true, false]
  | .t7 => [false]
  | .t8 => [false, false]
  | .t9 => [true, false]
  | .t10 => [true, false]
  | .t11 => [false]

def subst : Tile → List Tile
  | .t0 => [.t0, .t1, .t2]
  | .t1 => [.t3, .t2]
  | .t2 => [.t3, .t7]
  | .t3 => [.t6]
  | .t4 => [.t10]
  | .t5 => [.t9]
  | .t6 => [.t1, .t7]
  | .t7 => [.t4, .t3]
  | .t8 => [.t3, .t11]
  | .t9 => [.t8]
  | .t10 => [.t2, .t3]
  | .t11 => [.t5]

def code (a : Tile) := lead (src a) :: bodyBits a
def decode (v : List Tile) := v.flatMap code
def morph (v : List Tile) := v.flatMap subst
def image (a : Tile) := rewrite (code a)

inductive Walk : Vertex → List Tile → Vertex → Prop
  | nil (p) : Walk p [] p
  | cons (a : Tile) {v q} : Walk (dst a) v q → Walk (src a) (a :: v) q

theorem join_walk {p u q} (hu : Walk p u q) {v r} (hv : Walk q v r) : Walk p (u ++ v) r := by
  induction hu with
  | nil => exact hv
  | cons a _ ih => exact .cons a (ih hv)

theorem tile_walk (a : Tile) : Walk (advance (src a)) (subst a) (advance (dst a)) := by
  cases a with
  | t0 => exact (.cons .t0 (.cons .t1 (.cons .t2 (.nil _))))
  | t1 => exact (.cons .t3 (.cons .t2 (.nil _)))
  | t2 => exact (.cons .t3 (.cons .t7 (.nil _)))
  | t3 => exact (.cons .t6 (.nil _))
  | t4 => exact (.cons .t10 (.nil _))
  | t5 => exact (.cons .t9 (.nil _))
  | t6 => exact (.cons .t1 (.cons .t7 (.nil _)))
  | t7 => exact (.cons .t4 (.cons .t3 (.nil _)))
  | t8 => exact (.cons .t3 (.cons .t11 (.nil _)))
  | t9 => exact (.cons .t8 (.nil _))
  | t10 => exact (.cons .t2 (.cons .t3 (.nil _)))
  | t11 => exact (.cons .t5 (.nil _))

theorem morph_walk {p v q} (hv : Walk p v q) : Walk (advance p) (morph v) (advance q) := by
  induction hv with
  | nil => exact .nil _
  | cons a _ ih => exact join_walk (tile_walk a) ih

theorem src_interior (b : Tile) : src b ≠ .v2 := by cases b <;> decide

theorem cut_at (a : Tile) (h : dst a ≠ .v2) (r : List Bool) :
    rewrite (code a ++ lead (dst a) :: r) = image a ++ rewrite (lead (dst a) :: r) := by
  cases a <;> first | rfl | exact False.elim (h rfl)

theorem split_at_cut {p v q} (hv : Walk p v q) (a : Tile) (ha : dst a = p) :
    rewrite (code a ++ decode v) = image a ++ rewrite (decode v) := by
  cases hv with
  | nil => simp [decode, image, rewrite]
  | @cons b w q hw =>
    have hh : dst a ≠ .v2 := ha ▸ src_interior b
    have e := cut_at a hh (bodyBits b ++ decode w)
    rw [ha] at e
    exact e

theorem balance (a : Tile) :
    image a ++ guardBits (dst a) = guardBits (src a) ++ decode (subst a) := by
  cases a <;> decide

theorem scan_walk {p v q} (hv : Walk p v q) :
    rewrite (decode v) ++ guardBits q = guardBits p ++ decode (morph v) := by
  induction hv with
  | nil => simp [decode, morph, rewrite]
  | @cons a w q hw ih =>
    change rewrite (code a ++ decode w) ++ _ = _ ++ decode (subst a ++ morph w)
    rw [split_at_cut hw a rfl, List.append_assoc, ih, ← List.append_assoc, balance]
    simp [decode, List.append_assoc]

def seed : List Tile := [.t0, .t1, .t2, .t3, .t2, .t3, .t7, .t6, .t3, .t7, .t6, .t4, .t3, .t1, .t7, .t6, .t4, .t3, .t1, .t7, .t10, .t6, .t3, .t2, .t4, .t3, .t1, .t7, .t10, .t6, .t3, .t2, .t4, .t3, .t2, .t3, .t1, .t7, .t6, .t3, .t7, .t10, .t6, .t3, .t11]

def orbit : ℕ → List Tile
  | 0 => seed
  | n+1 => morph (orbit n)

theorem orbit_walk (n : ℕ) : Walk .v0 (orbit n) .v2 := by
  induction n with
  | zero => exact (.cons .t0 (.cons .t1 (.cons .t2 (.cons .t3 (.cons .t2 (.cons .t3 (.cons .t7 (.cons .t6 (.cons .t3 (.cons .t7 (.cons .t6 (.cons .t4 (.cons .t3 (.cons .t1 (.cons .t7 (.cons .t6 (.cons .t4 (.cons .t3 (.cons .t1 (.cons .t7 (.cons .t10 (.cons .t6 (.cons .t3 (.cons .t2 (.cons .t4 (.cons .t3 (.cons .t1 (.cons .t7 (.cons .t10 (.cons .t6 (.cons .t3 (.cons .t2 (.cons .t4 (.cons .t3 (.cons .t2 (.cons .t3 (.cons .t1 (.cons .t7 (.cons .t6 (.cons .t3 (.cons .t7 (.cons .t10 (.cons .t6 (.cons .t3 (.cons .t11 (.nil _))))))))))))))))))))))))))))))))))))))))))))))
  | succ n ih => exact morph_walk ih

theorem coding (n : ℕ) : word (n+7) = decode (orbit n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change rewrite (word (n+7)) = _
    rw [ih]
    simpa [guardBits, orbit] using scan_walk (orbit_walk n)

def tileWeight : ℕ → Tile → ℤ
  | 0, t => (code t).length
  | k+1, t => ((subst t).map (tileWeight k)).sum

def mass (k : ℕ) (v : List Tile) := (v.map (tileWeight k)).sum

theorem mass_append (k : ℕ) (u v : List Tile) :
    mass k (u ++ v) = mass k u + mass k v := by simp [mass]

theorem mass_next (k : ℕ) (v : List Tile) : mass (k+1) v = mass k (morph v) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    change tileWeight (k+1) t + mass (k+1) v = mass k (subst t ++ morph v)
    rw [mass_append, ih]
    rfl

theorem mass_length (v : List Tile) : mass 0 v = ((decode v).length : ℤ) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    change ((code t).length : ℤ) + mass 0 v = ((code t ++ decode v).length : ℤ)
    simp [ih]

theorem mass_orbit (k n : ℕ) : mass k (orbit n) = ((word (n+k+7)).length : ℤ) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero, coding, mass_length]
  | succ k ih =>
    rw [mass_next]
    simpa [orbit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem mass_recurrence (v : List Tile) :
    mass 6 v = mass 5 v + mass 4 v + mass 3 v - mass 2 v - mass 1 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have ht : tileWeight 6 t = tileWeight 5 t + tileWeight 4 t + tileWeight 3 t - tileWeight 2 t - tileWeight 1 t := by
      cases t <;> decide
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem ref_step (n : ℕ) : reference (n+5) = 2 * reference (n+4) - reference (n+2) := rfl

theorem ref_long (n : ℕ) : reference (n+13) = reference (n+12) + reference (n+11) + reference (n+10) - reference (n+9) - reference (n+8) := by
  have h0 : reference (n+13) = 2*reference (n+12) - reference (n+10) := ref_step (n+8)
  have h1 : reference (n+12) = 2*reference (n+11) - reference (n+9) := ref_step (n+7)
  have h2 : reference (n+11) = 2*reference (n+10) - reference (n+8) := ref_step (n+6)
  omega

set_option maxRecDepth 10000 in
theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by rw [← mass_orbit 0 0]; decide
  | 8 => by rw [← mass_orbit 1 0]; decide
  | 9 => by rw [← mass_orbit 2 0]; decide
  | 10 => by rw [← mass_orbit 3 0]; decide
  | 11 => by rw [← mass_orbit 4 0]; decide
  | 12 => by rw [← mass_orbit 5 0]; decide
  | n+13 => by
    have h := mass_recurrence (orbit n)
    simp only [mass_orbit] at h
    rw [ref_long]
    rw [← all_lengths (n+12), ← all_lengths (n+11), ← all_lengths (n+10), ← all_lengths (n+9), ← all_lengths (n+8)]
    exact h

/-- From round two on, adding three to the length gives five times a Fibonacci number. -/
theorem affine_fib_step : ∀ n : ℕ,
    reference (n+4) = reference (n+3) + reference (n+2) + 3
  | 0 => by decide
  | n+1 => by
    have h := affine_fib_step n
    change 2*reference (n+4) - reference (n+2) =
      reference (n+4) + reference (n+3) + 3
    omega

theorem fib_formula : ∀ n : ℕ, reference (n+2) + 3 = 5*(Nat.fib (n+3) : ℤ)
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    have h0 := fib_formula n
    have h1 : reference (n+3) + 3 = 5*(Nat.fib (n+4) : ℤ) := fib_formula (n+1)
    change reference (n+4) + 3 = 5*(Nat.fib (n+5) : ℤ)
    have hf : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two
    rw [hf, Nat.cast_add, affine_fib_step]
    omega

theorem word_fibonacci (n : ℕ) :
    ((word (n+2)).length : ℤ) + 3 = 5*(Nat.fib (n+3) : ℤ) := by
  rw [all_lengths, fib_formula]

end OMA.S_oeis_a289107

theorem OMA.solution : type_of% @OMA.S_oeis_a289107.main := OMA.S_oeis_a289107.all_lengths
