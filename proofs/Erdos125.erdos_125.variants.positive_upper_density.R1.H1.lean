import OMAReductions.R_Erdos125_erdos_125_variants_positive_upper_density_R1

-- Step Erdos125.erdos_125.variants.positive_upper_density.R1.H1: hypothesis H1 of reduction Erdos125.erdos_125.variants.positive_upper_density.R1
-- Credit: @shenxicao
import Mathlib

open scoped Pointwise Classical
open Filter

theorem OMA.sum_split (b : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, b ^ i = (if 0 ∈ s then 1 else 0) +
      b * ∑ j ∈ (s.filter (0 < ·)).image (· - 1), b ^ j := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < i)]
  have h1 : (s.filter (fun i => ¬ 0 < i)) = if 0 ∈ s then {0} else ∅ := by
    ext x
    by_cases h : 0 ∈ s
    · simp only [h, if_true, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩; omega
      · rintro rfl; exact ⟨h, by omega⟩
    · simp only [h, if_false, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hx0
      have hx' : x = 0 := by omega
      subst hx'
      exact h hx
  have h2 : ∑ j ∈ (s.filter (0 < ·)).image (· - 1), b ^ j =
      ∑ i ∈ s.filter (0 < ·), b ^ (i - 1) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    simp only at hxy
    omega
  rw [h1, h2, Finset.mul_sum]
  have h3 : ∑ i ∈ s.filter (0 < ·), b ^ i = ∑ i ∈ s.filter (0 < ·), b * b ^ (i - 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    rw [← pow_succ']
    congr 1
    omega
  rw [h3, add_comm]
  split_ifs <;> simp

theorem OMA.digits01 (b : ℕ) (hb : 2 ≤ b) :
    ∀ n : ℕ, ∀ s : Finset ℕ, n = ∑ i ∈ s, b ^ i → ∀ d ∈ Nat.digits b n, d = 0 ∨ d = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn d hd
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp at hd
    rw [Nat.digits_def' (by omega) hpos] at hd
    rw [OMA.sum_split] at hn
    set t := (s.filter (0 < ·)).image (· - 1)
    set e : ℕ := if 0 ∈ s then 1 else 0 with he
    have he1 : e ≤ 1 := by rw [he]; split_ifs <;> omega
    have hmod : n % b = e := by
      rw [hn, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hdiv : n / b = ∑ j ∈ t, b ^ j := by
      rw [hn, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rcases List.mem_cons.mp hd with h | h
    · rw [h, hmod]; omega
    · exact ih (n / b) (Nat.div_lt_self hpos (by omega)) t hdiv d h

theorem OMA.mem_A (b : ℕ) (hb : 2 ≤ b) (s : Finset ℕ) :
    (Nat.digits b (∑ i ∈ s, b ^ i)).toFinset ⊆ {0, 1} := by
  intro d hd
  rw [List.mem_toFinset] at hd
  rcases OMA.digits01 b hb _ s rfl d hd with h | h <;> simp [h]

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1.H1 := by
  rintro ⟨c, hc, hH⟩
  set S := ({x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0, 1}} +
    {x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0, 1}}) with hS
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hfreq : ∃ᶠ N in atTop, (1 / (c : ℝ)) ≤ S.partialDensity Set.univ N := by
    rw [frequently_atTop]
    intro M
    obtain ⟨N, hMN, hN1, hNc⟩ := hH M
    refine ⟨N, hMN, ?_⟩
    set F := (Finset.range N).filter fun n =>
      ∃ s t : Finset ℕ, n = (∑ i ∈ s, 3 ^ i) + (∑ j ∈ t, 4 ^ j) with hF
    have hsub : (F : Set ℕ) ⊆ S ∩ Set.Iio N := by
      intro n hn
      simp only [hF, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
      obtain ⟨hnN, s, t, rfl⟩ := hn
      refine ⟨Set.mem_add.mpr ⟨_, OMA.mem_A 3 (by norm_num) s, _, OMA.mem_A 4 (by norm_num) t, rfl⟩, hnN⟩
    have hfin : (S ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    have hcard : F.card ≤ (S ∩ Set.Iio N).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
    have hpd : S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
      simp [Set.partialDensity]
    rw [hpd, div_le_div_iff₀ hcR hNR, one_mul]
    have h1 : (N : ℝ) ≤ c * F.card := by exact_mod_cast hNc
    have h2 : (F.card : ℝ) ≤ (S ∩ Set.Iio N).ncard := by exact_mod_cast hcard
    nlinarith
  have hbdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun N => S.partialDensity Set.univ N) :=
    isBoundedUnder_of ⟨1, fun N => Set.partialDensity_le_one _ _ N⟩
  have := le_limsup_of_frequently_le hfreq hbdd
  unfold Set.upperDensity
  have : (0 : ℝ) < 1 / (c : ℝ) := by positivity
  linarith
