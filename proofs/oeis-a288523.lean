import OMAStatements.S_oeis_a288523
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_oeis_a288523
inductive Token
  | a | b | c
  deriving DecidableEq

def code : Token → List Bool
  | .a => [false, true]
  | .b => [false, false, true]
  | .c => [false, false, false, true]

def subst : Token → List Token
  | .a => [.b]
  | .b => [.c]
  | .c => [.b, .a, .a]

def decode (v : List Token) : List Bool := v.flatMap code
def morph (v : List Token) : List Token := v.flatMap subst

@[simp] lemma decode_append (v w : List Token) :
    decode (v ++ w) = decode v ++ decode w := by simp [decode]

@[simp] lemma morph_append (v w : List Token) :
    morph (v ++ w) = morph v ++ morph w := by simp [morph]

/-- The prefix carries the boundary state; the fixed suffix is 01. -/
def encode (e : Bool) (v : List Token) : List Bool :=
  (if e then [false, false, true] else [false, true]) ++
    decode v ++ [false, true]

def extra (e : Bool) : List Token := if e then [.a, .a] else []

/-- Exact boundary equation for every finite token word, not just observed iterates. -/
theorem rewrite_tail (v : List Token) :
    rewrite (true :: (decode v ++ [false, true])) =
      [false, true] ++ decode (morph v) ++ [false, true] := by
  induction v with
  | nil => simp [decode, morph, rewrite]
  | cons t v ih =>
    cases t <;>
      simp [decode, morph, subst, code, rewrite, List.append_assoc] at ih ⊢ <;>
      simpa using ih

theorem rewrite_encode (e : Bool) (v : List Token) :
    rewrite (encode e v) = encode (!e) (extra e ++ morph v) := by
  cases e
  · simpa [encode, extra, decode, code, rewrite, List.append_assoc] using
      congrArg (fun w : List Bool => false :: w) (rewrite_tail v)
  · simpa [encode, extra, decode, code, rewrite, List.append_assoc] using
      congrArg (fun w : List Bool => [false, true, false, true] ++ w) (rewrite_tail v)

def phase : ℕ → Bool
  | 0 => false
  | n+1 => !(phase n)

def core : ℕ → List Token
  | 0 => []
  | n+1 => extra (phase n) ++ morph (core n)

/-- Every literal iterate after the initial 00 has the proved coded form. -/
theorem word_coding (n : ℕ) : word (n+1) = encode (phase n) (core n) := by
  induction n with
  | zero => simp [word, phase, core, encode, decode, rewrite]
  | succ n ih =>
    change rewrite (word (n+1)) = _
    rw [ih, rewrite_encode]
    rfl

/-- The cubic identity of the substitution's incidence matrix. -/
theorem morph_length_cubic (v : List Token) :
    (decode (morph (morph (morph v)))).length =
      (decode (morph v)).length + 2*(decode v).length := by
  induction v with
  | nil => simp [morph, decode]
  | cons t v ih =>
    cases t <;>
      simp [morph, subst, decode, code, List.append_assoc] at ih ⊢ <;> omega

/-- A shorter affine recurrence valid on every encoded state. -/
theorem encode_length_three (e : Bool) (v : List Token) :
    (rewrite (rewrite (rewrite (encode e v)))).length + 2 =
      (rewrite (encode e v)).length + 2*(encode e v).length := by
  have h := morph_length_cubic v
  cases e <;>
    simp only [rewrite_encode] <;>
    simp [encode, extra, morph, subst, decode, code, List.append_assoc] at h ⊢ <;>
    omega

theorem length_affine (n : ℕ) :
    (word (n+4)).length + 2 =
      (word (n+2)).length + 2*(word (n+1)).length := by
  have h := encode_length_three (phase n) (core n)
  rw [← word_coding n] at h
  exact h

/-- The exact source order-four relation, with no truncating subtraction. -/
theorem length_recurrence (n : ℕ) :
    (word (n+5)).length + 2*(word (n+1)).length =
      (word (n+4)).length + (word (n+3)).length + (word (n+2)).length := by
  have h := length_affine n
  have h1 := length_affine (n+1)
  norm_num only [Nat.add_assoc] at h1
  omega

theorem initial_lengths :
    (word 0).length = 2 ∧ (word 1).length = 4 ∧
    (word 2).length = 5 ∧ (word 3).length = 8 ∧
    (word 4).length = 11 := by simp [word, rewrite]




/-- Every source iterate has exactly the conjectured length. -/
theorem original_conjecture (n : ℕ) :
    ((word n).length : ℤ) = reference n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | _ | n
    · rfl
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · have h := length_recurrence n
      have hz : ((word (n+5)).length : ℤ) + 2*((word (n+1)).length : ℤ) =
          ((word (n+4)).length : ℤ) + ((word (n+3)).length : ℤ) +
          ((word (n+2)).length : ℤ) := by exact_mod_cast h
      rw [reference, ← ih (n+4) (by omega), ← ih (n+3) (by omega),
        ← ih (n+2) (by omega), ← ih (n+1) (by omega)]
      norm_num only [Nat.add_assoc] at *
      omega
end OMA.S_oeis_a288523

theorem OMA.solution : type_of% @OMA.S_oeis_a288523.main := OMA.S_oeis_a288523.original_conjecture
