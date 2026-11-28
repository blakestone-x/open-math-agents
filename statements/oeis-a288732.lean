import Mathlib.Data.Nat.Basic

/-!
# Binary replacement lengths in A288732

Source: https://oeis.org/A288732
Credit: @blakestone-x

Each pass reads the old word from left to right, consuming nonoverlapping matches.
The initial terms follow the OEIS name, table and generating function. In particular, a(2)=6.
-/

namespace OMA.S_oeis_a288732

def reference : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | n+5 => reference (n+4) + 2 * reference (n+1) - 2 * reference n

def rewrite : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: w => [true, false, false, false] ++ rewrite w
  | true :: false :: w => [false, true] ++ rewrite w
  | false :: true :: w => false :: rewrite (true :: w)
  | true :: true :: w => true :: rewrite (true :: w)

def word : ℕ → List Bool
  | 0 => [false, false]
  | n+1 => rewrite (word n)

theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  sorry

end OMA.S_oeis_a288732
