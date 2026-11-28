import OMAStatements.S_oeis_a324017

open OMA.S_oeis_a324017

/-- Even with the least representative, the third assertion fails at m=n=2.
The power tower of height two is 27, while the next array entry is 59. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324017.main) := by
  intro claims
  have he := claims.2.2 2 2 27 (by decide) (by decide) (by decide)
  exact (by decide : a 3 2 ≠ 27) he
