import OMAStatements.S_oeis_a287381

namespace OMA.S_oeis_a287381

/-- After the initial 00, blocks start with one and contain a bounded run of zeros. -/
inductive Block | z1 | z2 | z3

def code : Block → List Bool
  | .z1 => [true, false]
  | .z2 => [true, false, false]
  | .z3 => [true, false, false, false]

def subst : Block → List Block
  | .z1 => [.z2]
  | .z2 => [.z3, .z1]
  | .z3 => [.z3, .z2]

def seed : List Block := [.z1]
def decode (v : List Block) := v.flatMap code
def morph (v : List Block) := v.flatMap subst

theorem copy_zero (v : List Block) :
    rewrite (false :: decode v) = false :: rewrite (decode v) := by
  cases v with
  | nil => rfl
  | cons t v => cases t <;> rfl

theorem scan_blocks (v : List Block) : rewrite (decode v) = decode (morph v) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    have h := copy_zero v
    cases t <;>
      simp [decode, morph, code, subst, rewrite] at ih h ⊢ <;>
      simp_all

def step (v : List Block) := seed ++ morph v

def core : ℕ → List Block
  | 0 => []
  | n+1 => step (core n)

theorem word_core (n : ℕ) : word n = [false,false] ++ decode (core n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rewrite (word n) = _
    rw [ih]
    change [false, false, true, false] ++ rewrite (decode (core n)) = _
    rw [scan_blocks]
    simp [core, step, seed, decode, code]

/-- Tail mass after k substitutions, with no new blocks inserted. -/
def mass : ℕ → List Block → ℤ
  | 0, v => (decode v).length
  | k+1, v => mass k (morph v)

/-- Word length including the fixed prefix and the blocks it contributes. -/
def weight : ℕ → List Block → ℤ
  | 0, v => 2 + (decode v).length
  | k+1, v => weight k (step v)

theorem split_weight (k : ℕ) (u v : List Block) :
    weight k (u ++ v) = weight k u + mass k v := by
  induction k generalizing u v with
  | zero => simp [weight, mass, decode]; omega
  | succ k ih =>
    simpa [weight, mass, step, morph, List.append_assoc] using ih (step u) (morph v)

set_option maxRecDepth 16000 in
theorem recurrence (v : List Block) : weight 3 v = 1 * weight 2 v + 2 * weight 1 v - 1 * weight 0 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have hb : mass 3 [t] = 1 * mass 2 [t] + 2 * mass 1 [t] - 1 * mass 0 [t] := by cases t <;> decide
    have hlin (k : ℕ) : weight k ([t] ++ v) = weight k v + mass k [t] := by
      rw [split_weight k [t] v]
      have ht := split_weight k [] [t]
      have hv := split_weight k [] v
      simp only [List.nil_append] at ht hv
      omega
    change weight 3 ([t] ++ v) = 1 * weight 2 ([t] ++ v) + 2 * weight 1 ([t] ++ v) - 1 * weight 0 ([t] ++ v)
    simp only [hlin]
    omega

theorem weight_core (k n : ℕ) : weight k (core n) = ((word (n+k)).length : ℤ) := by
  induction k generalizing n with
  | zero => simp [word_core, weight, decode]; omega
  | succ k ih =>
    change weight k (core (n+1)) = _
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by
    have h := recurrence (core n)
    simp only [weight_core] at h
    change _ = 1 * reference (n+2) + 2 * reference (n+1) - 1 * reference n
    rw [← all_lengths (n+2), ← all_lengths (n+1), ← all_lengths n]
    exact h

end OMA.S_oeis_a287381

theorem OMA.solution : type_of% @OMA.S_oeis_a287381.main := OMA.S_oeis_a287381.all_lengths
