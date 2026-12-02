import Mathlib

theorem PEqualNP.Outside.L_gct_132 : ((∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ∧ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0) := by
  constructor
  · refine ⟨180 + 99 * Polynomial.X - Polynomial.X ^ 2, ?_⟩
    simp [Finset.prod_range_succ]
    ring
  · intro eq
    have h := congrArg (Polynomial.eval (0 : ℤ)) eq
    norm_num at h
