import OMAReductions.R_wp_de_polignac_s_conjecture_R1
import Mathlib
-- Step wp-de-polignac-s-conjecture.R1.H1: hypothesis H1 of reduction wp-de-polignac-s-conjecture.R1
-- Credit: @shenxicao

/-! For even `n = 2k > 0`, the hypothesis gives primes `p ≥ M` with `p + 2k` prime and no prime
`p + 2j` (`1 ≤ j < k`) in between; odd numbers in between are exactly these, and even numbers in
between exceed 2 so are composite. Hence the set is unbounded, so infinite. -/

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, rfl⟩ := hev
  have hk : 1 ≤ k := by omega
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hp, hodd, hpp, hpk, hgap⟩ := h k hk (a + 3)
  refine ⟨p, ⟨hpp, by rwa [show k + k = 2 * k by ring], fun q hq1 hq2 hq => ?_⟩, by omega⟩
  rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- even q > 2 is not prime
    have h2 : 2 ∣ q := ⟨t, by omega⟩
    have := (Nat.Prime.eq_one_or_self_of_dvd hq 2 h2)
    omega
  · -- odd q = p + 2j
    have hj := hgap ((q - p) / 2) (by omega) (by omega)
    have : p + 2 * ((q - p) / 2) = q := by omega
    rw [this] at hj
    exact hj hq
