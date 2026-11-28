import OMAStatements.S_oeis_a289131
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_oeis_a289131
def repeatWord (w : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => w ++ repeatWord w n

lemma repeatWord_add (w : List Bool) (m n : ℕ) :
    repeatWord w (m+n) = repeatWord w m ++ repeatWord w n := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    simpa [repeatWord, List.append_assoc, Nat.succ_add] using
      congrArg (fun v => w ++ v) ih

def A (t : ℕ) : List Bool := false :: repeatWord [true, false] t
def B (t : ℕ) : List Bool := false :: repeatWord [true, true, false] t

@[simp] lemma A_zero : A 0 = [false] := rfl
@[simp] lemma B_zero : B 0 = [false] := rfl
lemma A_succ (t : ℕ) : A (t+1) = [false, true] ++ A t := rfl
lemma B_succ (t : ℕ) : B (t+1) = [false, true, true] ++ B t := rfl

lemma rewrite_triples (s : ℕ) (u : List Bool) :
    rewrite (repeatWord [true, true, false] s ++ u) =
      repeatWord [true, false] (2*s) ++ rewrite u := by
  induction s with
  | zero => simp [repeatWord]
  | succ s ih =>
    rw [show 2*(s+1) = 2+2*s by omega, repeatWord_add _ 2 (2*s)]
    simpa [repeatWord, rewrite, List.append_assoc] using
      congrArg (fun v : List Bool => [true, false, true, false] ++ v) ih

/-- A paired block ends at a scanner boundary, for every possible suffix. -/
theorem rewrite_pair (t s : ℕ) (u : List Bool) :
    rewrite (A t ++ (B s ++ u)) = B t ++ (A (2*s+1) ++ rewrite u) := by
  induction t with
  | zero =>
    simpa [A, B, repeatWord, rewrite, List.append_assoc] using
      congrArg (fun v : List Bool => [false, false, true, false] ++ v)
        (rewrite_triples s u)
  | succ t ih =>
    simpa [A_succ, B_succ, rewrite, List.append_assoc] using
      congrArg (fun v : List Bool => [false, true, true] ++ v) ih

theorem rewrite_A (t : ℕ) : rewrite (A t) = B t := by
  induction t with
  | zero => simp [rewrite]
  | succ t ih =>
    simpa [A_succ, B_succ, rewrite] using
      congrArg (fun v : List Bool => [false, true, true] ++ v) ih

lemma rewrite_pair_nil (t s : ℕ) :
    rewrite (A t ++ B s) = B t ++ A (2*s+1) := by
  simpa [rewrite] using rewrite_pair t s []

def size : ℕ → ℕ
  | 0 => 1
  | m+1 => 2 * size m + 1

def core : ℕ → List Bool
  | 0 => [false, false, true, false]
  | m+1 => core m ++ A (size m) ++ B (size m)

/-- Both the exact image and the absence of a pending scanner letter. -/
theorem core_scanner (m : ℕ) :
    rewrite (core m) = core m ++ A (size m) ∧
    ∀ u, rewrite (core m ++ u) = rewrite (core m) ++ rewrite u := by
  induction m with
  | zero => simp [core, size, A, repeatWord, rewrite]
  | succ m ih =>
    constructor
    · simp only [core, List.append_assoc, ih.2, rewrite_pair, rewrite_pair_nil, List.append_nil,
        rewrite, ih.1, size]
    · intro u
      simp only [core, List.append_assoc, ih.2, rewrite_pair, rewrite_pair_nil, List.append_nil,
        rewrite, ih.1, size]

/-- The literal words at odd and positive even indices. -/
theorem word_blocks (m : ℕ) :
    word (2*m+1) = core m ∧
    word (2*m+2) = core m ++ A (size m) := by
  induction m with
  | zero => simp [word, core, size, A, repeatWord, rewrite]
  | succ m ih =>
    have ho : word (2*(m+1)+1) = core (m+1) := by
      rw [show 2*(m+1)+1 = (2*m+2)+1 by omega, word, ih.2,
        (core_scanner m).2, (core_scanner m).1, rewrite_A]
      simp [core, List.append_assoc]
    refine ⟨ho, ?_⟩
    rw [show 2*(m+1)+2 = (2*(m+1)+1)+1 by omega, word, ho,
      (core_scanner (m+1)).1]


@[simp] theorem length_A (t : ℕ) : (A t).length = 2*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [A_succ, List.length_append] at *; simp at *; omega

@[simp] theorem length_B (t : ℕ) : (B t).length = 3*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [B_succ, List.length_append] at *; simp at *; omega

@[simp] theorem zeros_A (t : ℕ) : (A t).count false = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [A_succ, ih]

@[simp] theorem zeros_B (t : ℕ) : (B t).count false = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [B_succ, ih]

@[simp] theorem ones_A (t : ℕ) : (A t).count true = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [A_succ, ih]

@[simp] theorem ones_B (t : ℕ) : (B t).count true = 2*t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [B_succ, ih]; omega

theorem size_formula (m : ℕ) : size m + 1 = 2*2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [size, pow_succ]; omega

theorem size_pos (m : ℕ) : 0 < size m := by
  cases m <;> simp [size]

theorem core_counts (m : ℕ) :
    (core m).length + 3*m+6 = 10*2^m ∧
    (core m).count false + 1 = 4*2^m ∧
    (core m).count true + 3*m+5 = 6*2^m := by
  induction m with
  | zero => simp [core]
  | succ m ih =>
    have hs := size_formula m
    simp only [core, List.length_append, length_A, length_B,
      List.count_append, zeros_A, zeros_B, ones_A, ones_B, pow_succ]
    omega

theorem odd_counts (m : ℕ) :
    (word (2*m+1)).length + 3*m+6 = 10*2^m ∧
    (word (2*m+1)).count false + 1 = 4*2^m ∧
    (word (2*m+1)).count true + 3*m+5 = 6*2^m := by
  rw [(word_blocks m).1]
  exact core_counts m

theorem even_counts (m : ℕ) :
    (word (2*m+2)).length + 3*m+7 = 14*2^m ∧
    (word (2*m+2)).count false + 1 = 6*2^m ∧
    (word (2*m+2)).count true + 3*m+6 = 8*2^m := by
  rw [(word_blocks m).2]
  have hc := core_counts m
  have hs := size_formula m
  simp only [List.length_append, length_A, List.count_append, zeros_A, ones_A]
  omega

theorem core_length_bound (m : ℕ) : m+4 ≤ (core m).length := by
  induction m with
  | zero => simp [core]
  | succ m ih => simp only [core, List.length_append, length_A, length_B]; omega

lemma core_prefix_succ (m : ℕ) : core m <+: core (m+1) := by
  exact ⟨A (size m) ++ B (size m), by simp [core, List.append_assoc]⟩

theorem core_prefix {m n : ℕ} (h : m ≤ n) : core m <+: core n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n hn ih => exact ih.trans (core_prefix_succ n)

lemma repeatWord_succ_right (w : List Bool) (m : ℕ) :
    repeatWord w (m+1) = repeatWord w m ++ w := by
  simpa [repeatWord] using repeatWord_add w m 1

theorem A_ends (t : ℕ) (ht : 0 < t) : ∃ u, A t = u ++ [true, false] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  refine ⟨false :: repeatWord [true, false] s, ?_⟩
  simp [A, repeatWord_succ_right]

theorem B_ends (t : ℕ) (ht : 0 < t) : ∃ u, B t = u ++ [true, false] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  refine ⟨(false :: repeatWord [true, true, false] s) ++ [true], ?_⟩
  simp [B, repeatWord_succ_right, List.append_assoc]

theorem core_ends (m : ℕ) : ∃ u, core m = u ++ [true, false] := by
  cases m with
  | zero => exact ⟨[false, false], rfl⟩
  | succ m =>
    obtain ⟨u, hu⟩ := B_ends (size m) (size_pos m)
    exact ⟨core m ++ A (size m) ++ u, by simp [core, hu, List.append_assoc]⟩

theorem even_ends (m : ℕ) : ∃ u, word (2*m+2) = u ++ [true, false] := by
  obtain ⟨u, hu⟩ := A_ends (size m) (size_pos m)
  exact ⟨core m ++ u, by simp [(word_blocks m).2, hu, List.append_assoc]⟩


theorem length_affine (n : ℕ) :
    (word (n+5)).length + 2*(word (n+1)).length =
      3*(word (n+3)).length + 3 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 := (odd_counts m).1
    have h1 := (odd_counts (m+1)).1
    have h2 := (odd_counts (m+2)).1
    rw [show n+1 = 2*m+1 by omega, show n+3 = 2*(m+1)+1 by omega,
      show n+5 = 2*(m+2)+1 by omega]
    simp only [pow_succ, show m+2 = (m+1)+1 by omega] at h2
    simp only [pow_succ] at h1
    norm_num only [Nat.add_assoc, Nat.mul_add, Nat.add_mul] at *
    omega
  · have h0 := (even_counts m).1
    have h1 := (even_counts (m+1)).1
    have h2 := (even_counts (m+2)).1
    rw [show n+1 = 2*m+2 by omega, show n+3 = 2*(m+1)+2 by omega,
      show n+5 = 2*(m+2)+2 by omega]
    simp only [pow_succ, show m+2 = (m+1)+1 by omega] at h2
    simp only [pow_succ] at h1
    norm_num only [Nat.add_assoc, Nat.mul_add, Nat.add_mul] at *
    omega

/-- The exact order-five relation in A289131, beginning at index 6. -/
theorem length_recurrence (n : ℕ) :
    (word (n+6)).length + 3*(word (n+3)).length + 2*(word (n+2)).length =
      (word (n+5)).length + 3*(word (n+4)).length + 2*(word (n+1)).length := by
  have h0 := length_affine n
  have h1 := length_affine (n+1)
  norm_num only [Nat.add_assoc] at h1
  omega

theorem initial_lengths :
    (word 0).length = 2 ∧ (word 1).length = 4 ∧
    (word 2).length = 7 ∧ (word 3).length = 11 ∧
    (word 4).length = 18 ∧ (word 5).length = 28 := by
  simp [word, rewrite]



/-- The original conjecture, for every literal iterate including index 0. -/
theorem original_length_conjecture (n : ℕ) :
    ((word n).length : ℤ) = reference n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | n
    · rfl
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · simp [word, rewrite, reference]
    · have h := length_recurrence n
      have hz : ((word (n+6)).length : ℤ) + 3*((word (n+3)).length : ℤ) +
          2*((word (n+2)).length : ℤ) = ((word (n+5)).length : ℤ) +
          3*((word (n+4)).length : ℤ) + 2*((word (n+1)).length : ℤ) := by
        exact_mod_cast h
      rw [reference, ← ih (n+5) (by omega), ← ih (n+4) (by omega),
        ← ih (n+3) (by omega), ← ih (n+2) (by omega), ← ih (n+1) (by omega)]
      norm_num only [Nat.add_assoc] at *
      omega

end OMA.S_oeis_a289131

theorem OMA.solution : type_of% @OMA.S_oeis_a289131.main := OMA.S_oeis_a289131.original_length_conjecture
