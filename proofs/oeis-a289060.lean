import OMAStatements.S_oeis_a289060
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace OMA.S_oeis_a289060

/-- The tail is a concatenation of 1 and 10. -/
inductive Tail : List Bool → Prop
  | nil : Tail []
  | one {w} : Tail w → Tail (true :: w)
  | pair {w} : Tail w → Tail (true :: false :: w)

def zeros : List Bool → ℕ
  | [] => 0
  | true :: w => zeros w
  | false :: w => zeros w + 1

theorem scan_one {w} (h : Tail w) : rewrite (true :: w) = true :: rewrite w := by
  cases h <;> rfl

/-- Rewriting a 10 adds one letter and preserves its zero.
    An extra leading 1 restores a possible block boundary at the left edge. -/
theorem scan_tail {w} (h : Tail w) :
    Tail (true :: rewrite w) ∧ zeros (rewrite w) = zeros w ∧
    (rewrite w).length = w.length + zeros w := by
  induction h with
  | nil => exact ⟨.one .nil, rfl, rfl⟩
  | one h ih =>
    rw [scan_one h]
    exact ⟨.one ih.1, ih.2.1, by simp [zeros, ih.2.2, Nat.add_right_comm]⟩
  | pair h ih =>
    refine ⟨.pair (.one ih.1), ?_, ?_⟩
    · simp [rewrite, zeros, ih.2.1]
    · simp [rewrite, zeros, ih.2.2]; omega

def fixedPrefix : List Bool := [false, false, true, false, false, true, true, false, true, false, false, true, true, false, true, true, false, true, false, false, true, true, true, false]
def added : List Bool := [true, true, false, true, true, false, true, false, true, false, true, true]

theorem scan_prefix (v : List Bool) : rewrite (fixedPrefix ++ v) = fixedPrefix ++ added ++ rewrite v := by
  rfl

theorem next_tail {v} (h : Tail v) : Tail (added ++ rewrite v) := by
  have h' := (scan_tail h).1
  exact (Tail.one (Tail.pair (Tail.one (Tail.pair (Tail.pair (Tail.pair (Tail.one h')))))))

/-- After six iterations, every step adds four new tail zeros and
    twelve fixed letters plus one letter per old tail zero. -/
theorem shape (n : ℕ) : ∃ v : List Bool, word (n+6) = fixedPrefix ++ v ∧ Tail v ∧
    zeros v = 3 + 4*n ∧ v.length = 12 + 13*n + 2*n*n := by
  induction n with
  | zero =>
    refine ⟨[true, true, false, true, true, false, true, false, true, true, true, true], rfl, (Tail.one (Tail.pair (Tail.one (Tail.pair (Tail.pair (Tail.one (Tail.one (Tail.one (Tail.one Tail.nil))))))))), rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, hw, ht, hz, hl⟩ := ih
    refine ⟨added ++ rewrite v, ?_, next_tail ht, ?_, ?_⟩
    · change rewrite (word (n+6)) = _
      rw [hw, scan_prefix, List.append_assoc]
    · change zeros (rewrite v) + 4 = _
      rw [(scan_tail ht).2.1, hz]
      omega
    · rw [List.length_append, (scan_tail ht).2.2, hz, hl]
      change 12 + _ = _
      ring

theorem size_formula (n : ℕ) :
    ((word (n+6)).length : ℤ) = 36 + 13*(n:ℤ) + 2*(n:ℤ)*(n:ℤ) := by
  obtain ⟨v, hw, _, _, hl⟩ := shape n
  rw [hw, List.length_append, hl]
  change ((24 + (12 + 13*n + 2*n*n) : ℕ) : ℤ) = _
  push_cast
  ring

theorem all_lengths : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | 8 => by decide
  | n+9 => by
    change _ = 3 * reference (n+8) - 3 * reference (n+7) + reference (n+6)
    rw [← all_lengths (n+8), ← all_lengths (n+7), ← all_lengths (n+6)]
    rw [size_formula (n+3), size_formula (n+2), size_formula (n+1), size_formula n]
    push_cast
    ring

end OMA.S_oeis_a289060

theorem OMA.solution : type_of% @OMA.S_oeis_a289060.main := OMA.S_oeis_a289060.all_lengths
