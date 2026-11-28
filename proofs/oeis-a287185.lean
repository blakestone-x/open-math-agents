import OMAStatements.S_oeis_a287185

namespace OMA.S_oeis_a287185

/-- A block is a one followed by the indicated number of zeros. -/
inductive Block | z3 | z5 | z6

def code : Block → List Bool
  | .z3 => [true, false, false, false]
  | .z5 => [true, false, false, false, false, false]
  | .z6 => [true, false, false, false, false, false, false]

def subst : Block → List Block
  | .z3 => [.z6]
  | .z5 => [.z3, .z6]
  | .z6 => [.z3, .z3, .z5]

def decode (v : List Block) := v.flatMap code
def morph (v : List Block) := v.flatMap subst

inductive Phase | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8

def front : Phase → List Bool
  | .p0 => [false, false]
  | .p1 => [false, false]
  | .p2 => [false, false]
  | .p3 => [false, false]
  | .p4 => [false, false]
  | .p5 => [false, false]
  | .p6 => [false, false]
  | .p7 => [false, false]
  | .p8 => [false, false]

def back : Phase → List Bool
  | .p0 => [true, false, false, false, false, false, true, false, false, false, true, false]
  | .p1 => [true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false]
  | .p2 => [true, false, false, false, false, false, true, false, false, false, true, false, false]
  | .p3 => [true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false]
  | .p4 => [true, false, false, false, true, false, false, false, true, false, false, false, false]
  | .p5 => [true, false, false, false, false, false, false, true, false, false, false, true, false]
  | .p6 => [true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false]
  | .p7 => [true, false, false, false, false, false, false, true, false, false, false, true, false, false]
  | .p8 => [true, false, false, false, false, false, true, false, false, false, false, false, false, true, false]

def advance : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p3
  | .p3 => .p4
  | .p4 => .p5
  | .p5 => .p6
  | .p6 => .p7
  | .p7 => .p8
  | .p8 => .p4

def leftBlocks : Phase → List Block
  | .p0 => [.z5]
  | .p1 => [.z5]
  | .p2 => [.z5]
  | .p3 => [.z5]
  | .p4 => [.z5]
  | .p5 => [.z5]
  | .p6 => [.z5]
  | .p7 => [.z5]
  | .p8 => [.z5]

def rightBlocks : Phase → List Block
  | .p0 => []
  | .p1 => [.z6, .z3, .z3]
  | .p2 => [.z3]
  | .p3 => [.z3, .z3, .z5]
  | .p4 => [.z6]
  | .p5 => [.z3]
  | .p6 => [.z6, .z3]
  | .p7 => [.z3, .z3]
  | .p8 => [.z3, .z6]

def guardBits : List Bool := [false, false, false, false]

def image (t : Block) := rewrite (code t)
def step (s : Phase) (v : List Block) := leftBlocks s ++ morph v ++ rightBlocks s

theorem starts (s : Phase) (v : List Block) :
    ∃ r : List Bool, decode v ++ back s = true :: r := by
  cases v with
  | nil => cases s <;> exact ⟨_, rfl⟩
  | cons t v => cases t <;> exact ⟨_, rfl⟩

theorem cut_block (t : Block) (r : List Bool) :
    rewrite (code t ++ true :: r) = image t ++ rewrite (true :: r) := by
  cases t <;> rfl

theorem cut_front (s : Phase) (r : List Bool) :
    rewrite (front s ++ true :: r) = rewrite (front s) ++ rewrite (true :: r) := by
  cases s <;> rfl

theorem block_boundary (t : Block) :
    image t ++ guardBits = guardBits ++ decode (subst t) := by
  cases t <;> decide

theorem left_boundary (s : Phase) :
    rewrite (front s) ++ guardBits = front (advance s) ++ decode (leftBlocks s) := by
  cases s <;> decide

theorem scan_interior (s : Phase) (v : List Block) :
    rewrite (decode v ++ back s) =
      guardBits ++ (decode (morph v) ++ (decode (rightBlocks s) ++ back (advance s))) := by
  induction v with
  | nil => cases s <;> decide
  | cons t v ih =>
    have cut : rewrite (code t ++ (decode v ++ back s)) =
        image t ++ rewrite (decode v ++ back s) := by
      obtain ⟨r, hr⟩ := starts s v
      rw [hr, cut_block]
    change rewrite ((code t ++ decode v) ++ back s) = _
    rw [List.append_assoc, cut, ih, ← List.append_assoc (image t), block_boundary]
    simp [morph, decode, List.append_assoc]

def render (s : Phase) (v : List Block) := front s ++ (decode v ++ back s)

theorem scan_render (s : Phase) (v : List Block) :
    rewrite (render s v) = render (advance s) (step s v) := by
  have cut : rewrite (front s ++ (decode v ++ back s)) =
      rewrite (front s) ++ rewrite (decode v ++ back s) := by
    obtain ⟨r, hr⟩ := starts s v
    rw [hr, cut_front]
  rw [render, cut, scan_interior, ← List.append_assoc (rewrite (front s)), left_boundary]
  simp [render, step, decode, List.append_assoc]

def orbit : ℕ → Phase × List Block
  | 0 => (.p0, [])
  | n+1 => (advance (orbit n).1, step (orbit n).1 (orbit n).2)

theorem coding (n : ℕ) : word (n+3) = render (orbit n).1 (orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih => exact (congrArg rewrite ih).trans (scan_render _ _)

def tileWeight : ℕ → Block → ℤ
  | 0, t => (code t).length
  | k+1, t => ((subst t).map (tileWeight k)).sum

def mass (k : ℕ) (v : List Block) := (v.map (tileWeight k)).sum

theorem mass_append (k : ℕ) (u v : List Block) :
    mass k (u ++ v) = mass k u + mass k v := by simp [mass]

theorem mass_next (k : ℕ) (v : List Block) : mass (k+1) v = mass k (morph v) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    change tileWeight (k+1) t + mass (k+1) v = mass k (subst t ++ morph v)
    rw [mass_append, ih]
    rfl

def margin : ℕ → Phase → ℤ
  | 0, s => ((front s).length : ℤ) + (back s).length
  | k+1, s => margin k (advance s) + mass k (leftBlocks s) + mass k (rightBlocks s)

def weight (k : ℕ) (s : Phase) (v : List Block) := margin k s + mass k v

theorem weight_next (k : ℕ) (s : Phase) (v : List Block) :
    weight (k+1) s v = weight k (advance s) (step s v) := by
  simp only [weight, margin, mass_next, step, mass_append]
  omega

theorem mass_length (v : List Block) : mass 0 v = ((decode v).length : ℤ) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    change ((code t).length : ℤ) + mass 0 v = ((code t ++ decode v).length : ℤ)
    simp [ih]

theorem weight_orbit (k n : ℕ) : weight k (orbit n).1 (orbit n).2 =
    ((word (n+k+3)).length : ℤ) := by
  induction k generalizing n with
  | zero =>
    rw [coding]
    simp [weight, margin, mass_length, render]
    omega
  | succ k ih =>
    rw [weight_next]
    simpa [orbit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem mass_recurrence (v : List Block) :
    mass 8 v = 3 * mass 6 v + mass 5 v + mass 3 v - 3 * mass 1 v - mass 0 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have ht : tileWeight 8 t = 3 * tileWeight 6 t + tileWeight 5 t + tileWeight 3 t - 3 * tileWeight 1 t - tileWeight 0 t := by
      cases t <;> decide
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem recurrence (s : Phase) (v : List Block) :
    weight 8 s v = 3 * weight 6 s v + weight 5 s v + weight 3 s v - 3 * weight 1 s v - weight 0 s v := by
  have hs : margin 8 s = 3 * margin 6 s + margin 5 s + margin 3 s - 3 * margin 1 s - margin 0 s := by
    cases s <;> decide
  have hv := mass_recurrence v
  unfold weight
  omega

theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by rw [← weight_orbit 0 0]; decide
  | 4 => by rw [← weight_orbit 1 0]; decide
  | 5 => by rw [← weight_orbit 2 0]; decide
  | 6 => by rw [← weight_orbit 3 0]; decide
  | 7 => by rw [← weight_orbit 4 0]; decide
  | 8 => by rw [← weight_orbit 5 0]; decide
  | 9 => by rw [← weight_orbit 6 0]; decide
  | 10 => by rw [← weight_orbit 7 0]; decide
  | n+11 => by
    have h := recurrence (orbit n).1 (orbit n).2
    simp only [weight_orbit] at h
    change _ = 3 * reference (n+9) + reference (n+8) + reference (n+6) - 3 * reference (n+4) - reference (n+3)
    rw [← all_lengths (n+9), ← all_lengths (n+8), ← all_lengths (n+6), ← all_lengths (n+4), ← all_lengths (n+3)]
    exact h

/-- The recurrence as printed, or its stated starting index, fails this finite check. -/
theorem printed_recurrence_check :
    ((word 8).length : ℤ) = 311 ∧ 3 * reference 6 + reference 5 + reference 3 - 3 * reference 2 - reference 1 = 300 ∧ (311 : ℤ) ≠ 300 := by
  rw [all_lengths]
  decide

end OMA.S_oeis_a287185

theorem OMA.solution : type_of% @OMA.S_oeis_a287185.main := OMA.S_oeis_a287185.all_lengths
