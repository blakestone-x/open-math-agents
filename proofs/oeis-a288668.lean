import OMAStatements.S_oeis_a288668
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_oeis_a288668
inductive Token
  | a | b | c
  deriving DecidableEq

def code : Token → List Bool
  | .a => [false, false]
  | .b => [false, true, true, false]
  | .c => [false, true, false, false, false]

def subst : Token → List Token
  | .a => [.b]
  | .b => [.c]
  | .c => [.a, .a, .b]

def decode (w : List Token) : List Bool := w.flatMap code

def morph (w : List Token) : List Token := w.flatMap subst

def tokenWord : ℕ → List Token
  | 0 => [.a]
  | n + 1 => morph (tokenWord n)

lemma decode_append (u v : List Token) :
    decode (u ++ v) = decode u ++ decode v := by
  simp [decode]

/-- Each entire code block is consumed before the arbitrary suffix is read. -/
lemma rewrite_code_append (t : Token) (w : List Bool) :
    rewrite (code t ++ w) = decode (subst t) ++ rewrite w := by
  cases t <;> simp [code, subst, decode, rewrite]

lemma rewrite_decode_append (u : List Token) (v : List Bool) :
    rewrite (decode u ++ v) = decode (morph u) ++ rewrite v := by
  induction u with
  | nil => simp [decode, morph]
  | cons t u ih =>
    simp only [decode, List.flatMap_cons, List.append_assoc]
    rw [rewrite_code_append]
    change decode (subst t) ++ rewrite (decode u ++ v) = _
    rw [ih]
    simp [morph, decode, List.append_assoc]

lemma rewrite_decode (u : List Token) :
    rewrite (decode u) = decode (morph u) := by
  simpa [rewrite] using rewrite_decode_append u []

/-- The coding describes every literal iterate, not just its length. -/
theorem word_eq_decode (n : ℕ) : word n = decode (tokenWord n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [word, tokenWord, ih, rewrite_decode]

lemma rewrite_word_append (n : ℕ) (v : List Bool) :
    rewrite (word n ++ v) = word (n+1) ++ rewrite v := by
  rw [word_eq_decode n, rewrite_decode_append, ← rewrite_decode,
    ← word_eq_decode n]
  rfl

/-- Stronger than the conjecture: an exact concatenation identity. -/
theorem word_three_steps (n : ℕ) :
    word (n+3) = word n ++ (word n ++ word (n+1)) := by
  induction n with
  | zero => simp [word, rewrite]
  | succ n ih =>
    change rewrite (word (n+3)) = _
    rw [ih, rewrite_word_append, rewrite_word_append]
    rfl

/-- Any additive weight on the two letters obeys the same recurrence. -/
def weight (f : Bool → ℕ) (w : List Bool) : ℕ := (w.map f).sum

theorem weighted_recurrence (f : Bool → ℕ) (n : ℕ) :
    weight f (word (n+3)) = weight f (word (n+1)) + 2*weight f (word n) := by
  rw [word_three_steps]
  simp only [weight, List.map_append, List.sum_append]
  omega

theorem length_recurrence (n : ℕ) :
    (word (n+3)).length = (word (n+1)).length + 2*(word n).length := by
  rw [word_three_steps]
  simp only [List.length_append]
  omega

theorem initial_lengths :
    (word 0).length = 2 ∧ (word 1).length = 4 ∧ (word 2).length = 5 := by
  simp [word, rewrite]




/-- The exact recorded conjectural connection, for every iterate. -/
theorem original_conjecture (n : ℕ) : (word n).length = reference n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · rfl
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · rw [length_recurrence, reference, ih (n+1) (by omega), ih n (by omega)]
end OMA.S_oeis_a288668

theorem OMA.solution : type_of% @OMA.S_oeis_a288668.main := OMA.S_oeis_a288668.original_conjecture
