import OMAStatements.S_oeis_a381015

-- Problem: A381015: a(n) = n + (number of trailing 0's of n).
-- Upstream: formal-conjectures statements/oeis-a381015.lean:0 (declaration OMA.S_oeis_a381015.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)


namespace OMA.A381015

open Finset

lemma four_pow_mod (e : ℕ) : 4 ^ e % 5 = 1 ∨ 4 ^ e % 5 = 4 := by
  induction e with
  | zero => left; rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> simp

/-- An odd power is `1 mod 5` only if the base is. -/
lemma mod_five_of_odd_pow {s d : ℕ} (hd : Odd d) (h : s ^ d % 5 = 1) : s % 5 = 1 := by
  obtain ⟨e, rfl⟩ := hd
  rw [Nat.pow_mod] at h
  have hr : s % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize s % 5 = r at h hr ⊢
  interval_cases r
  · simp at h
  · rfl
  · exfalso
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h
    rcases four_pow_mod e with h' | h' <;> omega
  · exfalso
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h
    rcases four_pow_mod e with h' | h' <;> omega
  · exfalso
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h

lemma ten_pow_add_one_mod_three (n : ℕ) : (10 ^ n + 1) % 3 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod]; norm_num

lemma sq_mod_three (s : ℕ) : s ^ 2 % 3 ≠ 2 := by
  rw [Nat.pow_mod]
  have hr : s % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize s % 3 = r at hr ⊢
  interval_cases r <;> norm_num

lemma ten_pow_add_one_mod_five (n : ℕ) (hn : 1 ≤ n) : (10 ^ n + 1) % 5 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_mod, pow_succ, Nat.mul_mod]; norm_num

/-- `10^n + 1` is not a perfect `d`-th power for a prime `d`. -/
lemma not_prime_pow {n s d : ℕ} (hn : 1 ≤ n) (hd : d.Prime) (h : s ^ d = 10 ^ n + 1) : False := by
  rcases hd.eq_two_or_odd' with rfl | hodd
  · exact sq_mod_three s (by rw [h]; exact ten_pow_add_one_mod_three n)
  have hd3 : 3 ≤ d := by
    rcases hodd with ⟨e, he⟩
    have := hd.two_le
    omega
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with hs | hs
    · interval_cases s
      · rw [zero_pow hd.ne_zero] at h; omega
      · rw [one_pow] at h; omega
    · exact hs
  have hs5 : s % 5 = 1 :=
    mod_five_of_odd_pow hodd (by rw [h]; exact ten_pow_add_one_mod_five n hn)
  have hs6 : 6 ≤ s := by omega
  have hsodd : s % 2 = 1 := by
    have h2 : (s ^ d) % 2 = 1 := by
      rw [h, Nat.add_mod, Nat.pow_mod]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ]; norm_num
    rw [Nat.pow_mod] at h2
    have hr : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize s % 2 = r at h2 hr ⊢
    interval_cases r
    · rw [zero_pow hd.ne_zero] at h2; simp at h2
    · rfl
  -- geometric sum
  set x := s - 1 with hx
  have hsx : s = x + 1 := by omega
  set Φ := ∑ i ∈ range d, s ^ i with hΦ
  have hgeom : Φ * x + 1 = s ^ d := by
    have := geom_sum_mul_add x d
    rw [← hsx] at this
    exact this
  have hΦx : Φ * x = 10 ^ n := by omega
  have hΦodd : Φ % 2 = 1 := by
    rw [hΦ, Finset.sum_nat_mod]
    have : ∀ i ∈ range d, s ^ i % 2 = 1 := by
      intro i _
      rw [Nat.pow_mod, hsodd, one_pow]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, smul_eq_mul, mul_one]
    exact Nat.odd_iff.mp hodd
  have hΦge : s ≤ Φ := by
    rw [hΦ]
    have h1 : (1 : ℕ) ∈ range d := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => s ^ i) (fun i _ => Nat.zero_le _) h1
    simpa using this
  -- Φ is a power of five
  have hdvd : Φ ∣ 2 ^ n * 5 ^ n := by
    rw [← mul_pow]; norm_num; exact ⟨x, hΦx.symm⟩
  have hcop : Nat.Coprime Φ (2 ^ n) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hΦodd
  have hdvd5 : Φ ∣ 5 ^ n := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 hdvd5
  -- lifting the exponent at 5
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hlte := padicValNat.pow_sub_pow (p := 5) (by decide) (x := s) (y := 1) (by omega)
    (by rw [Nat.dvd_iff_mod_eq_zero]; omega) (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    hd.ne_zero
  rw [one_pow, ← hgeom, Nat.add_sub_cancel, ← hx] at hlte
  have hx0 : x ≠ 0 := by omega
  have hΦ0 : Φ ≠ 0 := by omega
  rw [padicValNat.mul hΦ0 hx0] at hlte
  have hvd : padicValNat 5 d ≤ 1 := by
    by_cases h5 : d = 5
    · subst h5; simp
    · have : Fact d.Prime := ⟨hd⟩
      rw [padicValNat_primes (Ne.symm h5)]; omega
  have hvΦ : padicValNat 5 Φ = j := by rw [hj, padicValNat.prime_pow]
  have hj1 : j ≤ 1 := by omega
  have : Φ ≤ 5 := by
    rw [hj]
    calc 5 ^ j ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
      _ = 5 := by norm_num
  omega


lemma not_perfect_power {n t e : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (h : 10 ^ n + 1 = t ^ e) :
    False := by
  obtain ⟨d, hd, hde⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  obtain ⟨f, rfl⟩ := hde
  exact not_prime_pow (s := t ^ f) hn hd (by rw [← pow_mul, mul_comm, h])

/-- If `B^n = m^k` then `k ≤ n`, for `B = 10^n + 1`. -/
lemma exponent_le {n m k : ℕ} (hn : 1 ≤ n) (h : (10 ^ n + 1) ^ n = m ^ k) : k ≤ n := by
  by_contra hkn
  push Not at hkn
  set B := 10 ^ n + 1 with hB
  have hB1 : 1 < B := by
    have : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hg : 0 < n.gcd k := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨g, n', k', hg0, hcop, hn', hk'⟩ := Nat.exists_coprime' hg
  have hn'0 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · rw [h0, zero_mul] at hn'; omega
    · exact h0
  have hk'n' : n' < k' := by
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_right g hc
    omega
  have h' : B ^ n' = m ^ k' := by
    apply Nat.pow_left_injective (n := g) (by omega)
    simp only
    rw [← pow_mul, ← pow_mul, ← hn', ← hk', h]
  have hk2 : 1 < k' := by omega
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hk2
  set q := n' * u / k' with hq
  have hdiv : n' * u = k' * q + 1 := by
    have := Nat.div_add_mod (n' * u) k'
    rw [hu] at this; rw [hq]; omega
  have h2 : B * (B ^ q) ^ k' = (m ^ u) ^ k' := by
    calc B * (B ^ q) ^ k' = B ^ (k' * q + 1) := by ring
      _ = B ^ (n' * u) := by rw [hdiv]
      _ = (B ^ n') ^ u := by rw [pow_mul]
      _ = (m ^ u) ^ k' := by rw [h', ← pow_mul, ← pow_mul, mul_comm]
  have hdvd : (B ^ q) ^ k' ∣ (m ^ u) ^ k' := ⟨B, by rw [← h2]; ring⟩
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by omega)).1 hdvd
  rw [ht, mul_pow] at h2
  have hpos : 0 < (B ^ q) ^ k' := by positivity
  have hBt : B = t ^ k' := Nat.eq_of_mul_eq_mul_right hpos (by rw [mul_comm (t ^ k')]; linarith [h2])
  exact not_perfect_power hn hk2 hBt


open OMA.S_oeis_a381015

/-- Eventual increments of `min` of two arithmetic progressions. -/
lemma eventually_min (x y : ℕ → ℕ) (c d : ℕ) (hx : ∀ h, x (h + 1) = x h + c)
    (hy : ∀ h, y (h + 1) = y h + d) :
    ∃ h₀, ∀ h, h₀ ≤ h → min (x (h + 1)) (y (h + 1)) = min (x h) (y h) + min c d := by
  have cx : ∀ h, x h = x 0 + h * c := by
    intro h; induction h with
    | zero => simp
    | succ h ih => rw [hx, ih, add_mul, one_mul, add_assoc]
  have cy : ∀ h, y h = y 0 + h * d := by
    intro h; induction h with
    | zero => simp
    | succ h ih => rw [hy, ih, add_mul, one_mul, add_assoc]
  refine ⟨x 0 + y 0, fun h hh => ?_⟩
  rw [hx, hy]
  rcases lt_trichotomy c d with hcd | rfl | hcd
  · have : h * c + h ≤ h * d := by
      have := Nat.mul_le_mul_left h (show c + 1 ≤ d by omega); linarith
    have hle : x h ≤ y h := by rw [cx, cy]; omega
    omega
  · omega
  · have : h * d + h ≤ h * c := by
      have := Nat.mul_le_mul_left h (show d + 1 ≤ c by omega); linarith
    have hle : y h ≤ x h := by rw [cx, cy]; omega
    omega

section speed
variable {a : ℕ}

lemma tower_lt (ha : 1 < a) (h : ℕ) : tower a h < tower a (h + 1) := by
  show tower a h < a ^ tower a h
  exact Nat.lt_pow_self ha

lemma tower_odd (ha : a % 2 = 1) (h : ℕ) : tower a h % 2 = 1 := by
  cases h with
  | zero => rfl
  | succ h => show a ^ tower a h % 2 = 1; rw [Nat.pow_mod, ha, one_pow]; rfl

lemma diff_succ (ha : 1 < a) (h : ℕ) :
    tower a (h + 2) - tower a (h + 1) =
      a ^ tower a h * (a ^ (tower a (h + 1) - tower a h) - 1) := by
  have hle := (tower_lt ha h).le
  obtain ⟨D, hD⟩ : ∃ D, tower a (h + 1) = tower a h + D := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  show a ^ tower a (h + 1) - a ^ tower a h = _
  rw [hD, Nat.add_sub_cancel_left, pow_add, Nat.mul_sub_one]

/-- The gap between consecutive tower levels. -/
def gap (a h : ℕ) : ℕ := tower a (h + 1) - tower a h

lemma gap_pos (ha : 1 < a) (h : ℕ) : 0 < gap a h := by
  have := tower_lt ha h; unfold gap; omega

lemma gap_even (ha : 1 < a) (hodd : a % 2 = 1) (h : ℕ) : Even (gap a h) := by
  have h1 := tower_lt ha h
  have h2 := tower_odd hodd h
  have h3 := tower_odd hodd (h + 1)
  rw [Nat.even_iff]; unfold gap; omega

lemma val_gap_succ (p : ℕ) [hp : Fact p.Prime] (ha : 1 < a) (hpa : ¬ p ∣ a) (h : ℕ) :
    padicValNat p (gap a (h + 1)) = padicValNat p (a ^ gap a h - 1) := by
  have hpow : 1 < a ^ gap a h := Nat.one_lt_pow (gap_pos ha h).ne' ha
  unfold gap
  rw [show h + 1 + 1 = h + 2 by ring, diff_succ ha,
    padicValNat.mul (pow_ne_zero _ (by omega)) (by unfold gap at hpow; omega),
    padicValNat.eq_zero_of_not_dvd (fun hd => hpa (hp.out.dvd_of_dvd_pow hd)), zero_add]

lemma val5_rec (ha : 1 < a) (h5 : a % 5 = 1) (h : ℕ) :
    padicValNat 5 (gap a (h + 1)) = padicValNat 5 (gap a h) + padicValNat 5 (a - 1) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hpa : ¬ 5 ∣ a := by omega
  rw [val_gap_succ 5 ha hpa]
  have := padicValNat.pow_sub_pow (p := 5) (by decide) (x := a) (y := 1) ha (by omega) hpa
    (gap_pos ha h).ne'
  rw [one_pow] at this
  rw [this, add_comm]

lemma val2_rec (ha : 1 < a) (hodd : a % 2 = 1) (h : ℕ) :
    padicValNat 2 (gap a (h + 1)) + 1 =
      padicValNat 2 (gap a h) + (padicValNat 2 (a + 1) + padicValNat 2 (a - 1)) := by
  have hpa : ¬ 2 ∣ a := by omega
  rw [val_gap_succ 2 ha hpa, padicValNat.pow_two_sub_one ha hpa (gap_pos ha h).ne'
    (gap_even ha hodd h)]
  ring

theorem speed (ha : 1 < a) (hodd : a % 2 = 1) (h5 : a % 5 = 1) (s : ℕ)
    (hs : min (padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1) (padicValNat 5 (a - 1)) = s) :
    HasConstantSpeed a s := by
  have h21 : 1 ≤ padicValNat 2 (a + 1) :=
    one_le_padicValNat_of_dvd (by omega) (by omega)
  obtain ⟨h₀, hh⟩ := eventually_min (fun h => padicValNat 2 (gap a h))
    (fun h => padicValNat 5 (gap a h)) (padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1)
    (padicValNat 5 (a - 1)) (fun h => by have := val2_rec ha hodd h; omega)
    (fun h => val5_rec ha h5 h)
  refine ⟨h₀, fun h hle => ?_⟩
  have key := hh h hle
  simp only [agreeingDigits]
  rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_five,
    Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_five, ← hs]
  exact key

end speed


lemma v2_of_mod4 {m : ℕ} (h : m % 4 = 2) : padicValNat 2 m = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : m = 2 * (m / 2) := by omega
  rw [hm, padicValNat.mul (by norm_num) (by omega), padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by omega)]

lemma val_ten_pow (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 5) (n : ℕ) :
    padicValNat p (10 ^ n) = n := by
  rw [padicValNat.pow _ _]
  rcases hp with rfl | rfl
  · rw [show (10 : ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]; ring
  · rw [show (10 : ℕ) = 5 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]; ring

lemma four_dvd_ten_pow {n : ℕ} (hn : 2 ≤ n) : 10 ^ n % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [pow_add, Nat.mul_mod]; norm_num

theorem solution_main : ∀ n : ℕ, 1 ≤ n →
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) ∧
    (¬ 10 ∣ n → IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n ∧
      HasConstantSpeed ((10 ^ n + 1) ^ n) n) := by
  intro n hn
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set x := 10 ^ n + 1 with hx
  set a := x ^ n with ha
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hx1 : 1 < x := by omega
  have ha1 : 1 < a := Nat.one_lt_pow (by omega) hx1
  have hx2 : x % 2 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hx, Nat.add_mod, pow_succ, Nat.mul_mod]; norm_num
  have hodd : a % 2 = 1 := by rw [ha, Nat.pow_mod, hx2, one_pow]; rfl
  have h5 : a % 5 = 1 := by
    rw [ha, Nat.pow_mod, hx, ten_pow_add_one_mod_five n hn, one_pow]; rfl
  -- the 5-adic constant
  have c5 : padicValNat 5 (a - 1) = n + padicValNat 5 n := by
    have := padicValNat.pow_sub_pow (p := 5) (by decide) (x := x) (y := 1) hx1
      (by rw [hx, Nat.add_sub_cancel]; exact dvd_pow (by norm_num) (by omega))
      (by rw [Nat.dvd_iff_mod_eq_zero, hx, ten_pow_add_one_mod_five n hn]; norm_num)
      (show n ≠ 0 by omega)
    rw [one_pow, hx, Nat.add_sub_cancel, val_ten_pow 5 (Or.inr rfl)] at this
    rw [ha, hx]; exact this
  -- the 2-adic constant
  have c2 : padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1 =
      if n = 1 then 2 else n + padicValNat 2 n := by
    split_ifs with h1
    · subst h1
      have e1 : a + 1 = 2 ^ 2 * 3 := by rw [ha, hx]; norm_num
      have e2 : a - 1 = 2 * 5 := by rw [ha, hx]; norm_num
      rw [e1, e2, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num),
        padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 5 by norm_num)]
    · have hn2 : 2 ≤ n := by omega
      have h4 := four_dvd_ten_pow hn2
      have hx4 : x % 4 = 1 := by rw [hx]; omega
      have ha4 : a % 4 = 1 := by rw [ha, Nat.pow_mod, hx4, one_pow]; rfl
      have va1 : padicValNat 2 (a + 1) = 1 := v2_of_mod4 (by omega)
      have hxodd : ¬ 2 ∣ x := by omega
      have lte := padicValNat.pow_two_sub_one hx1 hxodd (show 2 * n ≠ 0 by omega)
        (even_two_mul n)
      rw [v2_of_mod4 (show (x + 1) % 4 = 2 by omega), hx, Nat.add_sub_cancel,
        val_ten_pow 2 (Or.inl rfl), padicValNat.mul (by norm_num) (by omega), padicValNat_self,
        ← hx, pow_mul', ← ha, show a ^ 2 - 1 = a ^ 2 - 1 ^ 2 by norm_num, Nat.sq_sub_sq,
        padicValNat.mul (by omega) (by omega), va1] at lte
      omega
  have tz : trailingZeros n = min (padicValNat 2 n) (padicValNat 5 n) := by
    unfold trailingZeros
    rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_five]
  have spd : HasConstantSpeed a (n + trailingZeros n) := by
    apply speed ha1 hodd h5
    rw [c2, c5, tz]
    split_ifs with h1
    · subst h1; simp
    · omega
  refine ⟨spd, fun h10n => ⟨⟨⟨x, rfl⟩, fun k ⟨m, hm⟩ => exponent_le hn hm⟩, ?_⟩⟩
  have : trailingZeros n = 0 := by
    rw [tz]
    by_contra hne
    have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
    have h5' : 5 ∣ n := dvd_of_one_le_padicValNat (by omega)
    exact h10n (by
      have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 5) h2 h5'
      simpa using this)
  simpa [this] using spd

end OMA.A381015

theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := OMA.A381015.solution_main
