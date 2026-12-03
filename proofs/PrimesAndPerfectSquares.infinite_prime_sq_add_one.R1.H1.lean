import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1
import Mathlib
-- Step PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.H1: hypothesis H1 of reduction PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1
-- Credit: @shenxicao

/-! `100q² + 1 = (10q)² + 1`, `100q² + 80q + 17 = (10q + 4)² + 1` and
`100q² + 120q + 37 = (10q + 6)² + 1`, so each hypothesis instance gives an `n ≥ 10q` with
`n² + 1` prime; arbitrarily large such `n` exist. -/

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨q, hq, h1 | h2 | h3⟩ := h (a + 1)
  · refine ⟨10 * q, ?_, by omega⟩
    show Prime ((10 * q) ^ 2 + 1)
    have : (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 := by ring
    rw [this]; exact Nat.prime_iff.mp h1
  · refine ⟨10 * q + 4, ?_, by omega⟩
    show Prime ((10 * q + 4) ^ 2 + 1)
    have : (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 := by ring
    rw [this]; exact Nat.prime_iff.mp h2
  · refine ⟨10 * q + 6, ?_, by omega⟩
    show Prime ((10 * q + 6) ^ 2 + 1)
    have : (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 := by ring
    rw [this]; exact Nat.prime_iff.mp h3
