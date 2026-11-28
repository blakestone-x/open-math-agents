import OMAStatements.S_oeis_a289115

namespace OMA.S_oeis_a289115

/-- Vertices describe the information needed at a cut between two blocks. -/
inductive Vertex | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
  deriving DecidableEq

inductive Tile | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 | t9 | t10 | t11 | t12 | t13 | t14 | t15 | t16

def guardBits : Vertex → List Bool
  | .v0 => []
  | .v1 => [false]
  | .v2 => [false]
  | .v3 => [true]
  | .v4 => [true]
  | .v5 => []
  | .v6 => [true]
  | .v7 => [true]

def lead : Vertex → Bool
  | .v0 => false
  | .v1 => false
  | .v2 => true
  | .v3 => false
  | .v4 => true
  | .v5 => false
  | .v6 => false
  | .v7 => true

def advance : Vertex → Vertex
  | .v0 => .v0
  | .v1 => .v3
  | .v2 => .v3
  | .v3 => .v4
  | .v4 => .v4
  | .v5 => .v5
  | .v6 => .v2
  | .v7 => .v2

def src : Tile → Vertex
  | .t0 => .v0
  | .t1 => .v1
  | .t2 => .v2
  | .t3 => .v2
  | .t4 => .v2
  | .t5 => .v1
  | .t6 => .v3
  | .t7 => .v4
  | .t8 => .v4
  | .t9 => .v4
  | .t10 => .v4
  | .t11 => .v3
  | .t12 => .v3
  | .t13 => .v3
  | .t14 => .v4
  | .t15 => .v6
  | .t16 => .v7

def dst : Tile → Vertex
  | .t0 => .v1
  | .t1 => .v4
  | .t2 => .v4
  | .t3 => .v6
  | .t4 => .v7
  | .t5 => .v3
  | .t6 => .v2
  | .t7 => .v3
  | .t8 => .v4
  | .t9 => .v4
  | .t10 => .v5
  | .t11 => .v1
  | .t12 => .v3
  | .t13 => .v4
  | .t14 => .v4
  | .t15 => .v4
  | .t16 => .v3

def bodyBits : Tile → List Bool
  | .t0 => [false, true, false, false, false, true, false, false, true, false, false]
  | .t1 => [true, true, false, false, true]
  | .t2 => [false, true, true, false, true]
  | .t3 => [true, false]
  | .t4 => [true, false]
  | .t5 => [true, false, true, true, false, false, true]
  | .t6 => [false]
  | .t7 => [false, false, true]
  | .t8 => [false, true]
  | .t9 => []
  | .t10 => []
  | .t11 => [false]
  | .t12 => [true]
  | .t13 => [true]
  | .t14 => [false, false, true]
  | .t15 => [true, false, true]
  | .t16 => [true, false, false, true]

def subst : Tile → List Tile
  | .t0 => [.t0, .t5]
  | .t1 => [.t6, .t3, .t15]
  | .t2 => [.t11, .t1]
  | .t3 => [.t12, .t6]
  | .t4 => [.t12, .t6]
  | .t5 => [.t6, .t4, .t16, .t13]
  | .t6 => [.t7]
  | .t7 => [.t7, .t13]
  | .t8 => [.t14]
  | .t9 => [.t9]
  | .t10 => [.t9, .t10]
  | .t11 => [.t7]
  | .t12 => [.t8]
  | .t13 => [.t8]
  | .t14 => [.t7, .t13]
  | .t15 => [.t2]
  | .t16 => [.t3, .t15]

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
  | t0 => exact (.cons .t0 (.cons .t5 (.nil _)))
  | t1 => exact (.cons .t6 (.cons .t3 (.cons .t15 (.nil _))))
  | t2 => exact (.cons .t11 (.cons .t1 (.nil _)))
  | t3 => exact (.cons .t12 (.cons .t6 (.nil _)))
  | t4 => exact (.cons .t12 (.cons .t6 (.nil _)))
  | t5 => exact (.cons .t6 (.cons .t4 (.cons .t16 (.cons .t13 (.nil _)))))
  | t6 => exact (.cons .t7 (.nil _))
  | t7 => exact (.cons .t7 (.cons .t13 (.nil _)))
  | t8 => exact (.cons .t14 (.nil _))
  | t9 => exact (.cons .t9 (.nil _))
  | t10 => exact (.cons .t9 (.cons .t10 (.nil _)))
  | t11 => exact (.cons .t7 (.nil _))
  | t12 => exact (.cons .t8 (.nil _))
  | t13 => exact (.cons .t8 (.nil _))
  | t14 => exact (.cons .t7 (.cons .t13 (.nil _)))
  | t15 => exact (.cons .t2 (.nil _))
  | t16 => exact (.cons .t3 (.cons .t15 (.nil _)))

theorem morph_walk {p v q} (hv : Walk p v q) : Walk (advance p) (morph v) (advance q) := by
  induction hv with
  | nil => exact .nil _
  | cons a _ ih => exact join_walk (tile_walk a) ih

theorem src_interior (b : Tile) : src b ≠ .v5 := by cases b <;> decide

theorem cut_at (a : Tile) (h : dst a ≠ .v5) (r : List Bool) :
    rewrite (code a ++ lead (dst a) :: r) = image a ++ rewrite (lead (dst a) :: r) := by
  cases a <;> first | rfl | exact False.elim (h rfl)

theorem split_at_cut {p v q} (hv : Walk p v q) (a : Tile) (ha : dst a = p) :
    rewrite (code a ++ decode v) = image a ++ rewrite (decode v) := by
  cases hv with
  | nil => simp [decode, image, rewrite]
  | @cons b w q hw =>
    have hh : dst a ≠ .v5 := ha ▸ src_interior b
    have e := cut_at a hh (bodyBits b ++ decode w)
    rw [ha] at e
    exact e

theorem balance (a : Tile) :
    guardBits (src a) ++ image a = decode (subst a) ++ guardBits (dst a) := by
  cases a <;> decide

theorem scan_walk {p v q} (hv : Walk p v q) :
    guardBits p ++ rewrite (decode v) = decode (morph v) ++ guardBits q := by
  induction hv with
  | nil => simp [decode, morph, rewrite]
  | @cons a w q hw ih =>
    change _ ++ rewrite (code a ++ decode w) = decode (subst a ++ morph w) ++ _
    rw [split_at_cut hw a rfl, ← List.append_assoc, balance, List.append_assoc, ih]
    simp [decode, List.append_assoc]

def seed : List Tile := [.t0, .t5, .t6, .t4, .t16, .t13, .t7, .t12, .t6, .t3, .t15, .t8, .t7, .t13, .t8, .t7, .t12, .t6, .t2, .t14, .t7, .t13, .t8, .t14, .t7, .t13, .t8, .t7, .t11, .t1, .t9, .t9, .t9, .t9, .t10]

def orbit : ℕ → List Tile
  | 0 => seed
  | n+1 => morph (orbit n)

theorem orbit_walk (n : ℕ) : Walk .v0 (orbit n) .v5 := by
  induction n with
  | zero => exact (.cons .t0 (.cons .t5 (.cons .t6 (.cons .t4 (.cons .t16 (.cons .t13 (.cons .t7 (.cons .t12 (.cons .t6 (.cons .t3 (.cons .t15 (.cons .t8 (.cons .t7 (.cons .t13 (.cons .t8 (.cons .t7 (.cons .t12 (.cons .t6 (.cons .t2 (.cons .t14 (.cons .t7 (.cons .t13 (.cons .t8 (.cons .t14 (.cons .t7 (.cons .t13 (.cons .t8 (.cons .t7 (.cons .t11 (.cons .t1 (.cons .t9 (.cons .t9 (.cons .t9 (.cons .t9 (.cons .t10 (.nil _))))))))))))))))))))))))))))))))))))
  | succ n ih => exact morph_walk ih

theorem coding (n : ℕ) : word (n+8) = decode (orbit n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change rewrite (word (n+8)) = _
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

theorem mass_orbit (k n : ℕ) : mass k (orbit n) = ((word (n+k+8)).length : ℤ) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero, coding, mass_length]
  | succ k ih =>
    rw [mass_next]
    simpa [orbit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem mass_recurrence (v : List Tile) :
    mass 7 v = 3 * mass 6 v - 3 * mass 5 v + 2 * mass 4 v - 2 * mass 3 v + mass 2 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have ht : tileWeight 7 t = 3 * tileWeight 6 t - 3 * tileWeight 5 t + 2 * tileWeight 4 t - 2 * tileWeight 3 t + tileWeight 2 t := by
      cases t <;> decide
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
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
  | 7 => by decide
  | 8 => by rw [← mass_orbit 0 0]; decide
  | 9 => by rw [← mass_orbit 1 0]; decide
  | 10 => by rw [← mass_orbit 2 0]; decide
  | 11 => by rw [← mass_orbit 3 0]; decide
  | 12 => by rw [← mass_orbit 4 0]; decide
  | 13 => by rw [← mass_orbit 5 0]; decide
  | 14 => by rw [← mass_orbit 6 0]; decide
  | n+15 => by
    have h := mass_recurrence (orbit n)
    simp only [mass_orbit] at h
    change _ = 3 * reference (n+14) - 3 * reference (n+13) + 2 * reference (n+12) - 2 * reference (n+11) + reference (n+10)
    rw [← all_lengths (n+14), ← all_lengths (n+13), ← all_lengths (n+12), ← all_lengths (n+11), ← all_lengths (n+10)]
    exact h

end OMA.S_oeis_a289115

theorem OMA.solution : type_of% @OMA.S_oeis_a289115.main := OMA.S_oeis_a289115.all_lengths
