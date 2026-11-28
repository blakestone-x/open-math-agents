import Mathlib.Data.Nat.Basic

/-!
# Binary replacement lengths in A288925

Source: https://oeis.org/A288925
Credit: @blakestone-x

Each pass reads the old word from left to right, consuming nonoverlapping matches.
The reference uses the published initial terms, including a(3)=13. The conjecture is stated with its original positive polarity.
-/

namespace OMA.S_oeis_a288925

def reference : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 13
  | 4 => 26
  | n+5 => reference (n+4) + reference (n+3) + 3 * reference (n+1) - 2 * reference n

def rewrite : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: w => [true, false, false, false] ++ rewrite w
  | true :: false :: w => [false, false, false, true] ++ rewrite w
  | false :: true :: w => false :: rewrite (true :: w)
  | true :: true :: w => true :: rewrite (true :: w)

def word : ℕ → List Bool
  | 0 => [false, false]
  | n+1 => rewrite (word n)

theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  sorry

end OMA.S_oeis_a288925
