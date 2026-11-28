import OMAStatements.S_oeis_a308355
open OMA.S_oeis_a308355

private theorem prefix_le (xs ys : List ℕ) : common xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [common]
  | cons x xs ih =>
    cases ys with
    | nil => simp [common]
    | cons y ys =>
      simp only [common, List.length_cons]
      split
      · have := ih ys
        omega
      · omega

/-- The first row has length one, while there are two palindromic partitions of two. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308355.main) := by
  intro claim
  obtain ⟨M, hM⟩ := claim 1 (by decide)
  have h := hM M (Nat.le_refl M)
  have bound := prefix_le (row 1) (row M)
  rw [h] at bound
  exact (by decide : ¬ palCount (1+1) ≤ (row 1).length) bound
