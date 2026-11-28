import OMAStatements.S_oeis_a288476

namespace OMA.S_oeis_a288476

/-- Blocks end in 1, so the scanner finishes every block before reading the next. -/
inductive Block | a | b | c

def code : Block → List Bool
  | .a => [true]
  | .b => [false,true]
  | .c => [false,false,true]

def subst : Block → List Block
  | .a => [.b, .a]
  | .b => [.c, .a]
  | .c => [.b, .b, .b, .a]

def decode (v : List Block) := v.flatMap code
def morph (v : List Block) := v.flatMap subst

theorem scan_blocks (v : List Block) : rewrite (decode v) = decode (morph v) := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    cases t <;> simp [decode, morph, code, subst, rewrite] at ih ⊢ <;> exact ih

def core : ℕ → List Block
  | 0 => [.b, .b]
  | n+1 => morph (core n)

theorem word_core (n : ℕ) : word (n+1) = decode (core n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg rewrite ih).trans (scan_blocks _)

def mass : ℕ → List Block → ℤ
  | 0, v => (decode v).length
  | n+1, v => mass n (morph v)

theorem mass_append (k : ℕ) (u v : List Block) : mass k (u ++ v) = mass k u + mass k v := by
  induction k generalizing u v with
  | zero => simp [mass, decode]
  | succ k ih => simpa [mass, morph] using ih (morph u) (morph v)

theorem block_identity (v : List Block) :
    mass 3 v = 1 * mass 2 v + 4 * mass 1 v - 2 * mass 0 v := by
  induction v with
  | nil => decide
  | cons t v ih =>
    have h : mass 3 [t] = 1 * mass 2 [t] + 4 * mass 1 [t] - 2 * mass 0 [t] := by
      cases t <;> decide
    change mass 3 ([t] ++ v) = 1 * mass 2 ([t] ++ v) + 4 * mass 1 ([t] ++ v) - 2 * mass 0 ([t] ++ v)
    simp only [mass_append]
    omega

theorem mass_core (k n : ℕ) : mass k (core n) = ((word (n+k+1)).length : ℤ) := by
  induction k generalizing n with
  | zero => simp [mass, word_core]
  | succ k ih =>
    change mass k (core (n+1)) = _
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n+4 => by
    have h := block_identity (core n)
    simp only [mass_core] at h
    rw [show reference (n+4) = 1 * reference (n+3) + 4 * reference (n+2) - 2 * reference (n+1) by rfl]
    rw [← all_lengths (n+3), ← all_lengths (n+2), ← all_lengths (n+1)]
    exact h

end OMA.S_oeis_a288476

theorem OMA.solution : type_of% @OMA.S_oeis_a288476.main := OMA.S_oeis_a288476.all_lengths
