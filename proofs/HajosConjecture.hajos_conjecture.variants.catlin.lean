import FormalConjectures.Wikipedia.HajosConjecture

/-!
# Catlin counterexamples to Hajós' conjecture

A 13-vertex blow-up of `C₅` has chromatic number `≥ 7` and no `K₇`-subdivision;
iteratively adding a universal vertex gives counterexamples for all `k ≥ 7`.
-/

section
open SimpleGraph HajosConjecture

private def cn {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj | some a, some b => G.Adj a b | none, none => False | _, _ => True
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by rintro (_ | a) <;> first | exact id | exact G.loopless.irrefl _⟩

private theorem im {X : Type*} {H : SimpleGraph X} {a b x : X}
    (p : H.Walk a b) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) : x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons _ q =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    have hq := hx.resolve_left ha; rw [← q.dropLast_support_concat] at hq
    exact (List.mem_append.mp hq).resolve_right (by simpa only [List.mem_singleton] using hb)

private theorem uc {V : Type*} {n : ℕ} {G : SimpleGraph V} :
    ContainsSubdivision (completeGraph (Fin (n + 1))) (cn G) →
    ContainsSubdivision (completeGraph (Fin n)) G := by
  classical
  rintro ⟨f, P, M⟩
  have hov : ∃ d, (∀ a, a ≠ d → f a ≠ none) ∧ ∀ a b h, a ≠ d → b ≠ d → none ∉ (P a b h).support.tail.dropLast := by
    by_cases hf : ∃ a, f a = none
    · obtain ⟨d, hd⟩ := hf
      exact ⟨d, fun a ha h => ha (M.injective (h.trans hd.symm)), fun a b h _ _ hx => M.internal_avoid a b h none hx ⟨d, hd⟩⟩
    push Not at hf
    by_cases he : ∃ a b h, none ∈ (P a b h).support.tail.dropLast
    · obtain ⟨d, e, h, hm⟩ := he
      exact ⟨d, fun a _ => hf a, fun a b h' ha hb => M.internal_disjoint d e h a b h'
        (fun eq => by rcases Sym2.eq_iff.mp eq with ⟨e₁, _⟩ | ⟨e₂, _⟩; exact ha e₁.symm; exact hb e₂.symm) none hm⟩
    · exact ⟨0, fun a _ => hf a, fun a b h _ _ hm => he ⟨a, b, h, hm⟩⟩
  obtain ⟨d, hf, hP⟩ := hov
  let j := d.succAbove
  have hj : Function.Injective j := Fin.succAbove_right_injective
  have hn (a) : j a ≠ d := Fin.succAbove_ne _ _
  have hs (a) : ∃ v, some v = f (j a) := by cases e : f (j a) with | none => exact (hf _ (hn a) e).elim | some v => exact ⟨v, rfl⟩
  choose g hg using hs
  let ed {a b : Fin n} (h : (completeGraph _).Adj a b) : (completeGraph _).Adj (j a) (j b) := fun he => h (hj he)
  have sw : ∀ {u v : Option V} (p : (cn G).Walk u v), none ∉ p.support → ∀ a b, some a = u → some b = v →
      ∃ q : G.Walk a b, q.support.map some = p.support := fun p => by
    induction p with
    | nil => rintro _ a b rfl h; obtain rfl := Option.some.inj h; exact ⟨.nil, rfl⟩
    | @cons u w v e p ih =>
      rintro hp a b rfl hb
      have ht : none ∉ p.support := fun h => hp (List.mem_cons_of_mem _ h)
      cases w with
      | none => exact (ht p.start_mem_support).elim
      | some c => obtain ⟨q, hq⟩ := ih ht c b rfl hb; exact ⟨q.cons e, congrArg (List.cons (some a)) hq⟩
  choose Q hQ using fun a b (h : (completeGraph _).Adj a b) =>
    sw (P (j a) (j b) (ed h)) (fun hx => hP _ _ _ (hn a) (hn b) (im _ hx (hf _ (hn a)).symm (hf _ (hn b)).symm)) _ _ (hg a) (hg b)
  have mem (a b) (h : (completeGraph _).Adj a b) (x : V) (hx : x ∈ (Q a b h).support.tail.dropLast) :
      some x ∈ (P (j a) (j b) (ed h)).support.tail.dropLast := by
    rw [← hQ a b h]; simpa only [List.map_tail, List.map_dropLast] using List.mem_map_of_mem (f := some) hx
  refine ⟨g, Q, ⟨fun a b eq => hj (M.injective ((hg a).symm.trans ((congrArg some eq).trans (hg b)))),
    fun a b h => (Walk.isPath_def _).mpr (List.Nodup.of_map _ (hQ a b h ▸ (M.isPath (j a) (j b) (ed h)).support_nodup)),
    fun a b h x hx ⟨c, hc⟩ => M.internal_avoid _ _ _ _ (mem _ _ _ _ hx) ⟨j c, hc ▸ (hg c).symm⟩,
    fun a b h c e h' hne x hx hx' => M.internal_disjoint _ _ _ _ _ _
      (by simpa [Sym2.eq_iff, hj.eq_iff] using hne) _ (mem _ _ h x hx) (mem _ _ h' x hx')⟩⟩

private def bag (v : Fin 13) : Fin 5 :=
  if v < 3 then 0 else if v < 6 then 1 else if v < 8 then 2 else if v < 11 then 3 else 4
private def nb (i j : Fin 5) : Bool := decide (i + 1 = j ∨ j + 1 = i)

private def bg : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ (bag u = bag v ∨ nb (bag u) (bag v))
  symm := ⟨by rintro u v ⟨huv, h | h⟩; exact ⟨huv.symm, .inl h.symm⟩; exact ⟨huv.symm, .inr (by simpa [nb, or_comm] using h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def ls (B : Finset (Fin 13)) (i : Fin 5) := B.filter fun v => bag v = i
private def rs (B : Finset (Fin 13)) (i : Fin 5) := B.filter fun v => bag v ≠ i ∧ nb i (bag v) = false
private def bd (B : Finset (Fin 13)) (i : Fin 5) := (Finset.univ \ B).filter fun v => nb i (bag v) = true
private lemma mem_ls {B i v} : v ∈ ls B i ↔ v ∈ B ∧ bag v = i := Finset.mem_filter
private lemma mem_rs {B i v} : v ∈ rs B i ↔ v ∈ B ∧ bag v ≠ i ∧ nb i (bag v) = false := Finset.mem_filter
private lemma mem_bd {B i v} : v ∈ bd B i ↔ v ∉ B ∧ nb i (bag v) = true := by simp [bd]
private theorem bt : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c → bg.Adj a b ∨ bg.Adj a c ∨ bg.Adj b c := by unfold bg; decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem ce : ∀ B ∈ (Finset.univ : Finset (Fin 13)).powersetCard 7,
    ∃ i : Fin 5, (bd B i).card < (ls B i).card * (rs B i).card := by
  refine @of_decide_eq_true _ Finset.decidableDforallFinset ?_
  decide +kernel

theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture.variants.catlin := by
  classical
  intro k hk
  induction k, hk using Nat.le_induction with
  | succ n _ ih =>
    obtain ⟨V, _, G, hc, hs⟩ := ih
    refine ⟨Option V, inferInstance, cn G, le_chromaticNumber_iff_coloring.mpr fun m C => ?_, fun h => hs (uc h)⟩
    cases m with
    | zero => exact Fin.elim0 (C none)
    | succ m =>
      let e := (finSuccAboveEquiv (C none)).symm
      exact Nat.succ_le_succ (le_chromaticNumber_iff_coloring.mp hc m
        (Coloring.mk (fun x => e ⟨C (some x), C.valid (show (cn G).Adj (some x) none from trivial)⟩)
          fun {x y} h heq => C.valid (show (cn G).Adj (some x) (some y) from h) (congrArg Subtype.val (e.injective heq))))
  | base =>
    refine ⟨Fin 13, inferInstance, bg, le_chromaticNumber_iff_coloring.mpr fun m C => ?_, ?_⟩
    · by_contra! hm
      obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => C v)
        (by simp only [Fintype.card_fin]; omega : Fintype.card (Fin m) * 2 < Fintype.card (Fin 13))
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      rcases bt a b c hab hac hbc with h | h | h
      · exact C.valid h (ha.trans hb.symm)
      · exact C.valid h (ha.trans hc.symm)
      · exact C.valid h (hb.trans hc.symm)
    · rintro ⟨f, P, M⟩
      let B := Finset.univ.image f
      have hcard : B.card = 7 := by simp [B, Finset.card_image_of_injective _ M.injective]
      have hB (x) : x ∈ B ↔ x ∈ Set.range f := by simp [B, Set.mem_range]
      obtain ⟨i, hi⟩ := ce B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
      generalize hEdef : ls B i ×ˢ rs B i = E
      have we : ∀ {a b : Fin 13} (p : bg.Walk a b), bag a = i → bag b ≠ i → ∃ x ∈ p.support, nb i (bag x) = true := fun p => by
        induction p with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a v b h p ih =>
          intro ha hb
          by_cases hv : bag v = i
          · obtain ⟨x, hx, hn⟩ := ih hv hb; exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩
          · exact ⟨v, List.mem_cons_of_mem _ p.start_mem_support, ha ▸ h.2.resolve_left fun he => hv (he.symm.trans ha)⟩
      have hE (e : Fin 13 × Fin 13) : e ∈ E ↔ e.1 ∈ ls B i ∧ e.2 ∈ rs B i := by rw [← hEdef]; exact Finset.mem_product
      choose a ha using fun e : E => (hB e.1.1).mp (mem_ls.mp ((hE e.1).mp e.2).1).1
      choose b hb using fun e : E => (hB e.1.2).mp (mem_rs.mp ((hE e.1).mp e.2).2).1
      have norev : ∀ e ∈ E, (e.2, e.1) ∉ E := fun ⟨u, v⟩ he hr =>
        (mem_rs.mp ((hE (v, u)).mp hr).2).2.1 (mem_ls.mp ((hE (u, v)).mp he).1).2
      have ed (e : E) : (completeGraph (Fin 7)).Adj (a e) (b e) := fun eq => by
        have h : e.1.1 = e.1.2 := (ha e).symm.trans ((congrArg f eq).trans (hb e))
        rcases e with ⟨⟨u, v⟩, he⟩; dsimp at h; subst h; exact norev (u, u) he he
      have hit (e : E) : ∃ x ∈ bd B i, x ∈ (P (a e) (b e) (ed e)).support.tail.dropLast := by
        have he : (f (a e), f (b e)) ∈ E := by rw [ha e, hb e]; exact e.2
        obtain ⟨hl, hr⟩ := (hE _).mp he
        have hba := (mem_ls.mp hl).2; obtain ⟨hbb, hfar⟩ := (mem_rs.mp hr).2
        obtain ⟨x, hx, hn⟩ := we (P (a e) (b e) (ed e)) hba hbb
        have hself : ∀ j : Fin 5, nb j j = false := by decide
        have hint := im (P (a e) (b e) (ed e)) hx (by rintro rfl; simp [hba, hself] at hn) (by rintro rfl; simp [hfar] at hn)
        exact ⟨x, mem_bd.mpr ⟨fun hm => M.internal_avoid _ _ _ _ hint ((hB x).mp hm), hn⟩, hint⟩
      choose x hx hx' using hit
      have hle : E.card ≤ (bd B i).card :=
        Finset.card_le_card_of_injective (f := fun e : E => (⟨x e, hx e⟩ : bd B i)) fun u v eq => by
          have huv : s(a u, b u) = s(a v, b v) := by
            by_contra h
            have hxu : x u = x v := congrArg Subtype.val eq
            exact M.internal_disjoint _ _ (ed u) _ _ (ed v) h _ (hx' u) (hxu.symm ▸ hx' v)
          apply Subtype.ext
          rcases Sym2.eq_iff.mp huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Prod.ext ((ha u).symm.trans ((congrArg f h₁).trans (ha v))) ((hb u).symm.trans ((congrArg f h₂).trans (hb v)))
          · have h₃ := (ha u).symm.trans ((congrArg f h₁).trans (hb v))
            have h₄ := (hb u).symm.trans ((congrArg f h₂).trans (ha v))
            exact (norev u.1 u.2 (by simpa only [h₃, h₄] using (show (v.1.1, v.1.2) ∈ E from v.2))).elim
      rw [← hEdef, Finset.card_product] at hle; exact Nat.not_lt_of_ge hle hi

end
