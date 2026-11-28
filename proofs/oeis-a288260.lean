import OMAStatements.S_oeis_a288260

namespace OMA.S_oeis_a288260

namespace RuleA

/-- A block is a one followed by the indicated number of zeros. -/
inductive Block | z1 | z2 | z3 | z4

def code : Block → List Bool
  | .z1 => [true, false]
  | .z2 => [true, false, false]
  | .z3 => [true, false, false, false]
  | .z4 => [true, false, false, false, false]

def subst : Block → List Block
  | .z1 => [.z3]
  | .z2 => [.z4, .z1]
  | .z3 => [.z4, .z2]
  | .z4 => [.z4, .z3, .z1]

def decode (v : List Block) := v.flatMap code
def morph (v : List Block) := v.flatMap subst

inductive Phase | p0 | p1 | p2

def front : Phase → List Bool
  | .p0 => [false, false]
  | .p1 => [false, false]
  | .p2 => [false, false]

def back : Phase → List Bool
  | .p0 => [true, false]
  | .p1 => [true, false, false, false]
  | .p2 => [true, false, false]

def advance : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p0

def leftBlocks : Phase → List Block
  | .p0 => [.z1]
  | .p1 => [.z1]
  | .p2 => [.z1]

def rightBlocks : Phase → List Block
  | .p0 => []
  | .p1 => [.z4]
  | .p2 => [.z4]

def guardBits : List Bool := []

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

theorem coding (n : ℕ) : word (n+1) = render (orbit n).1 (orbit n).2 := by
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
    ((word (n+k+1)).length : ℤ) := by
  induction k generalizing n with
  | zero =>
    rw [coding]
    simp [weight, margin, mass_length, render]
    omega
  | succ k ih =>
    rw [weight_next]
    simpa [orbit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem mass_recurrence (v : List Block) :
    mass 4 v = 2 * mass 3 v + 2 * mass 1 v - 3 * mass 0 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have ht : tileWeight 4 t = 2 * tileWeight 3 t + 2 * tileWeight 1 t - 3 * tileWeight 0 t := by
      cases t <;> decide
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem recurrence (s : Phase) (v : List Block) :
    weight 4 s v = 2 * weight 3 s v + 2 * weight 1 s v - 3 * weight 0 s v := by
  have hs : margin 4 s = 2 * margin 3 s + 2 * margin 1 s - 3 * margin 0 s := by
    cases s <;> decide
  have hv := mass_recurrence v
  unfold weight
  omega

theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by rw [← weight_orbit 0 0]; decide
  | 2 => by rw [← weight_orbit 1 0]; decide
  | 3 => by rw [← weight_orbit 2 0]; decide
  | 4 => by rw [← weight_orbit 3 0]; decide
  | n+5 => by
    have h := recurrence (orbit n).1 (orbit n).2
    simp only [weight_orbit] at h
    change _ = 2 * reference (n+4) + 2 * reference (n+2) - 3 * reference (n+1)
    rw [← all_lengths (n+4), ← all_lengths (n+2), ← all_lengths (n+1)]
    exact h

end RuleA

namespace RuleB

/-- A block is a one followed by the indicated number of zeros. -/
inductive Block | z1 | z2 | z3

def code : Block → List Bool
  | .z1 => [true, false]
  | .z2 => [true, false, false]
  | .z3 => [true, false, false, false]

def subst : Block → List Block
  | .z1 => [.z3]
  | .z2 => [.z2, .z1, .z1]
  | .z3 => [.z2, .z1, .z2]

def decode (v : List Block) := v.flatMap code
def morph (v : List Block) := v.flatMap subst

inductive Phase | p0 | p1 | p2 | p3 | p4 | p5

def front : Phase → List Bool
  | .p0 => [false]
  | .p1 => [false, false]
  | .p2 => [false]
  | .p3 => [false, false]
  | .p4 => [false]
  | .p5 => [false, false]

def back : Phase → List Bool
  | .p0 => [true]
  | .p1 => [true, false]
  | .p2 => [true, false, false]
  | .p3 => [true]
  | .p4 => [true, false]
  | .p5 => [true, false, false]

def advance : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p3
  | .p3 => .p4
  | .p4 => .p5
  | .p5 => .p0

def leftBlocks : Phase → List Block
  | .p0 => []
  | .p1 => [.z1, .z1]
  | .p2 => []
  | .p3 => [.z1, .z1]
  | .p4 => []
  | .p5 => [.z1, .z1]

def rightBlocks : Phase → List Block
  | .p0 => []
  | .p1 => []
  | .p2 => [.z2, .z1]
  | .p3 => []
  | .p4 => []
  | .p5 => [.z2, .z1]

def guardBits : List Bool := [false]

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
  | 0 => (.p0, [.z1])
  | n+1 => (advance (orbit n).1, step (orbit n).1 (orbit n).2)

theorem coding (n : ℕ) : word (n+1) = render (orbit n).1 (orbit n).2 := by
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
    ((word (n+k+1)).length : ℤ) := by
  induction k generalizing n with
  | zero =>
    rw [coding]
    simp [weight, margin, mass_length, render]
    omega
  | succ k ih =>
    rw [weight_next]
    simpa [orbit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem mass_recurrence (v : List Block) :
    mass 4 v = 2 * mass 3 v + 2 * mass 1 v - 3 * mass 0 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have ht : tileWeight 4 t = 2 * tileWeight 3 t + 2 * tileWeight 1 t - 3 * tileWeight 0 t := by
      cases t <;> decide
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem recurrence (s : Phase) (v : List Block) :
    weight 4 s v = 2 * weight 3 s v + 2 * weight 1 s v - 3 * weight 0 s v := by
  have hs : margin 4 s = 2 * margin 3 s + 2 * margin 1 s - 3 * margin 0 s := by
    cases s <;> decide
  have hv := mass_recurrence v
  unfold weight
  omega

theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by rw [← weight_orbit 0 0]; decide
  | 2 => by rw [← weight_orbit 1 0]; decide
  | 3 => by rw [← weight_orbit 2 0]; decide
  | 4 => by rw [← weight_orbit 3 0]; decide
  | n+5 => by
    have h := recurrence (orbit n).1 (orbit n).2
    simp only [weight_orbit] at h
    change _ = 2 * reference (n+4) + 2 * reference (n+2) - 3 * reference (n+1)
    rw [← all_lengths (n+4), ← all_lengths (n+2), ← all_lengths (n+1)]
    exact h

end RuleB

end OMA.S_oeis_a288260

theorem OMA.solution : type_of% @OMA.S_oeis_a288260.main := fun n => ⟨OMA.S_oeis_a288260.RuleA.all_lengths n, OMA.S_oeis_a288260.RuleB.all_lengths n⟩
