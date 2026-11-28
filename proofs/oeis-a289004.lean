import OMAStatements.S_oeis_a289004
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace A289004

inductive Variant where
  | left   -- A289001: 01 -> 001
  | middle -- A289035: 01 -> 010
  | right  -- A289239: 01 -> 100
  deriving DecidableEq

def image01 : Variant → List Bool
  | .left => [false, false, true]
  | .middle => [false, true, false]
  | .right => [true, false, false]

def rewrite (v : Variant) : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: w => [false, false, true, false] ++ rewrite v w
  | false :: true :: w => image01 v ++ rewrite v w
  | true :: false :: w => [false, true, false] ++ rewrite v w
  | true :: true :: w => true :: rewrite v (true :: w)

def word (v : Variant) : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => rewrite v (word v n)

/-- Every 1 is followed by 0, so there are no `11` factors and the last letter
of every nonempty good word is 0. -/
def Good : List Bool → Prop
  | [] => True
  | false :: w => Good w
  | true :: false :: w => Good w
  | _ => False

lemma good_tail {b : Bool} {w : List Bool} (h : Good (b :: w)) : Good w := by
  cases b
  · exact h
  · cases w with
    | nil => exact False.elim h
    | cons c u =>
      cases c
      · exact h
      · exact False.elim h

lemma good_pair_tail {a b : Bool} {w : List Bool} (h : Good (a :: b :: w)) :
    Good w := good_tail (good_tail h)

lemma rewrite_left_zero (w : List Bool) :
    ∃ u, rewrite .left (false :: w) = false :: u := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons b u => cases b <;> simp [rewrite, image01]

theorem rewrite_good (v : Variant) (w : List Bool) (h : Good w) :
    Good (rewrite v w) := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => trivial
    | cons a w =>
      cases w with
      | nil =>
        cases a
        · trivial
        · exact False.elim h
      | cons b u =>
        have hu : Good u := good_pair_tail h
        have hr : Good (rewrite v u) :=
          ih u (by change u.length < _; simp only [List.length_cons]; omega) hu
        cases a <;> cases b
        · simpa [rewrite, Good] using hr
        · cases v with
          | middle => simpa [rewrite, image01, Good] using hr
          | right => simpa [rewrite, image01, Good] using hr
          | left =>
            cases u with
            | nil => exact False.elim h
            | cons c t =>
              cases c
              · obtain ⟨z, hz⟩ := rewrite_left_zero t
                simp only [hz, Good] at hr
                simpa [rewrite, image01, hz, Good] using hr
              · exact False.elim h
        · simpa [rewrite, Good] using hr
        · exact False.elim h

theorem word_good (v : Variant) (n : ℕ) : Good (word v n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact rewrite_good v _ ih

/-- Each consumed pair contributes exactly one 1; an odd final 0 contributes none. -/
theorem rewrite_ones (v : Variant) (w : List Bool) (h : Good w) :
    (rewrite v w).count true = w.length / 2 := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => simp [rewrite]
    | cons a w =>
      cases w with
      | nil => cases a <;> simp_all [rewrite, Good]
      | cons b u =>
        have hr := ih u
          (by change u.length < _; simp only [List.length_cons]; omega) (good_pair_tail h)
        have hm := Nat.mod_lt u.length (by omega : 0 < 2)
        have hd := Nat.mod_add_div u.length 2
        cases a <;> cases b <;> cases v <;>
          simp_all only [rewrite, image01, Good, List.count_append, List.count_cons,
            List.count_nil, List.length_cons, List.length_nil,
            show (true == true) = true from rfl, show (false == true) = false from rfl,
            List.nil_append, List.cons_append, Bool.false_eq_true, if_false, if_true] <;> omega

/-- The exact length identity, including the retained odd final letter. -/
theorem rewrite_length (v : Variant) (w : List Bool) (h : Good w) :
    (rewrite v w).length + w.count true + w.length % 2 = 2 * w.length := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => simp [rewrite]
    | cons a w =>
      cases w with
      | nil => cases a <;> simp_all [rewrite, Good]
      | cons b u =>
        have hr := ih u
          (by change u.length < _; simp only [List.length_cons]; omega) (good_pair_tail h)
        cases a <;> cases b <;> cases v <;>
          simp_all only [rewrite, image01, Good, List.length_append, List.count_cons,
            List.length_cons, List.length_nil,
            show (true == true) = true from rfl, show (false == true) = false from rfl,
            List.nil_append, List.cons_append, Bool.false_eq_true, if_false, if_true] <;> omega

lemma good_ones_bound (w : List Bool) (h : Good w) : 2 * w.count true ≤ w.length := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => simp
    | cons a u =>
      cases a
      · have ht := ih u (by change u.length < _; simp only [List.length_cons]; omega) h
        simpa only [List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true, if_false, if_true, add_zero, zero_add,
          List.length_cons] using Nat.le_succ_of_le ht
      · cases u with
        | nil => exact False.elim h
        | cons b t =>
          cases b
          · have ht := ih t (by change t.length < _; simp only [List.length_cons]; omega) h
            simp only [List.count_cons, show (true == true) = true from rfl, show (false == true) = false from rfl,
              Bool.false_eq_true, if_false, if_true, List.length_cons]
            omega
          · exact False.elim h


/-- A small arithmetic state derived from the literal scanner, not a presumed
linear recurrence for the source sequence. -/
def state : ℕ → ℕ × ℕ
  | 0 => (2, 0)
  | n + 1 =>
      let p := state n
      (2 * p.1 - p.2 - p.1 % 2, p.1 / 2)

def lengthSeq (n : ℕ) : ℕ := (state n).1
def onesSeq (n : ℕ) : ℕ := (state n).2

theorem word_counts (v : Variant) (n : ℕ) :
    (word v n).length = lengthSeq n ∧ (word v n).count true = onesSeq n := by
  induction n with
  | zero => simp [word, lengthSeq, onesSeq, state]
  | succ n ih =>
    have hl := rewrite_length v (word v n) (word_good v n)
    have ho := rewrite_ones v (word v n) (word_good v n)
    rw [ih.1, ih.2] at hl
    rw [ih.1] at ho
    constructor
    · change (rewrite v (word v n)).length =
        2 * lengthSeq n - onesSeq n - lengthSeq n % 2
      omega
    · exact ho

theorem common_length (v v' : Variant) (n : ℕ) :
    (word v n).length = (word v' n).length :=
  (word_counts v n).1.trans (word_counts v' n).1.symm

theorem count_dynamics (n : ℕ) :
    onesSeq (n+1) = lengthSeq n / 2 ∧
    lengthSeq (n+1) + onesSeq n + lengthSeq n % 2 = 2 * lengthSeq n := by
  constructor
  · rfl
  · have h := rewrite_length .middle (word .middle n) (word_good .middle n)
    change (word .middle (n+1)).length + _ + _ = _ at h
    simpa only [(word_counts .middle (n+1)).1,
      (word_counts .middle n).1, (word_counts .middle n).2] using h

theorem ones_bound (n : ℕ) : 2 * onesSeq n ≤ lengthSeq n := by
  have h := good_ones_bound (word .middle n) (word_good .middle n)
  simpa only [(word_counts .middle n).1, (word_counts .middle n).2] using h

theorem length_step_lower (n : ℕ) :
    lengthSeq n + lengthSeq n / 2 ≤ lengthSeq (n+1) := by
  have h := (count_dynamics n).2
  have hb := ones_bound n
  have hm := Nat.mod_lt (lengthSeq n) (by omega : 0 < 2)
  have hd := Nat.mod_add_div (lengthSeq n) 2
  omega

theorem length_lower (n : ℕ) : n + 2 ≤ lengthSeq n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := length_step_lower n
    omega

theorem length_pos (n : ℕ) : 0 < lengthSeq n := by
  have h := length_lower n
  omega

/-- A corrected scalar order-two relation with its exact rounding terms. -/
theorem length_floor_recurrence (n : ℕ) :
    lengthSeq (n+2) + lengthSeq n / 2 + lengthSeq (n+1) % 2 =
      2 * lengthSeq (n+1) := by
  have h := (count_dynamics (n+1)).2
  rw [(count_dynamics n).1] at h
  exact h




theorem arithmetic_counterexample : lengthSeq 22 = 268184 ∧ OMA.S_oeis_a289004.reference 22 = 268182 := by
  norm_num [lengthSeq, state, OMA.S_oeis_a289004.reference]

private theorem rewrite_agrees (w : List Bool) :
    OMA.S_oeis_a289004.rewrite w = rewrite .left w := by
  fun_induction OMA.S_oeis_a289004.rewrite w <;> simp_all [OMA.S_oeis_a289004.rewrite, rewrite, image01]

private theorem word_agrees (n : ℕ) : OMA.S_oeis_a289004.word n = word .left n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OMA.S_oeis_a289004.word, word, ih, rewrite_agrees]

end A289004

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289004.main) := by
  intro h
  have e := h 22
  rw [A289004.word_agrees, (A289004.word_counts .left 22).1,
    A289004.arithmetic_counterexample.1, A289004.arithmetic_counterexample.2] at e
  norm_num at e
