import OMAReductions.R_mo_462321_R1
import Mathlib
-- Step mo-462321.R1.H1: hypothesis H1 of reduction mo-462321.R1
-- Credit: @shenxicao

/-! An injective sequence of naturals tends to infinity: injective maps send cofinite to cofinite,
and on `ℕ` the cofinite filter is `atTop`. -/

open OMA.S_mo_462321 in
theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => f^[k] 7) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt hij
    · exact h j i hlt hij.symm
  have := hinj.tendsto_cofinite
  rwa [Nat.cofinite_eq_atTop] at this
