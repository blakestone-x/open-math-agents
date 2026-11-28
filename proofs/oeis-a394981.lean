import OMAStatements.S_oeis_a394981
open OMA.S_oeis_a394981

/-- At the first odd index both tiling counts, up to rectangle symmetry, equal one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394981.main) := by
  intro claim
  have h := claim 1 (by decide) (by decide)
  exact (by decide : count (1+1) ≠ 4 * count 1) h
