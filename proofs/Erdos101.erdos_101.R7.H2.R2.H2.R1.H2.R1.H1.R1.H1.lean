import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Linear 4-uniform hypergraph indexing of rich secants by extreme abscissae

For `a ≠ b`, let `S(a, b)` be the `t ∈ X` collinear with `(a, f a)` and `(b, f b)`.
Any two distinct `u, v ∈ S(a, b)` give `S(u, v) = S(a, b)`, and `NonCollinearFor 5 U` forces
`|S(a, b)| ≤ 4`. Indexing rich secants by `(min S, max S)` yields `E ⊆ X ×ˢ X` whose fibers
are `S(e.1, e.2).offDiag` of size `4 * 3 = 12`, and recording the two interior points
`y e < z e` gives `{e.1, y e, z e, e.2} = S(e.1, e.2)`, proving the hypergraph is linear.
-/

open EuclideanGeometry

private lemma secant_eq_iff (f : ℝ → ℝ) {a b u v t : ℝ} (hab : a ≠ b) (huv : u ≠ v)
    (hu : (b - a) * (f u - f a) = (f b - f a) * (u - a))
    (hv : (b - a) * (f v - f a) = (f b - f a) * (v - a)) :
    ((v - u) * (f t - f u) = (f v - f u) * (t - u)) ↔
      ((b - a) * (f t - f a) = (f b - f a) * (t - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  constructor <;> intro ht
  · have hmul : (v - u) * ((b - a) * (f t - f a) - (f b - f a) * (t - a)) = 0 := by
      linear_combination (b - a) * ht + (t - u) * (hv - hu) + (v - u) * hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hvu)
  · have hmul : (b - a) * ((v - u) * (f t - f u) - (f v - f u) * (t - u)) = 0 := by
      linear_combination (v - u) * ht - (t - u) * (hv - hu) - (v - u) * hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hba)

private lemma min'_lt_max' {s : Finset ℝ} (hs : 2 ≤ s.card) (hne : s.Nonempty) :
    s.min' hne < s.max' hne := by
  refine lt_of_le_of_ne (s.min'_le _ (s.max'_mem hne)) fun heq => ?_
  have hle1 : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have := s.min'_le a ha; have := s.le_max' a ha
    have := s.min'_le b hb; have := s.le_max' b hb
    linarith
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro U W X f hWU hnc hgraph
  let secant : ℝ → ℝ → Finset ℝ := fun a b =>
    X.filter (fun t => (b - a) * (f t - f a) = (f b - f a) * (t - a))
  have hleft_mem : ∀ {a b : ℝ}, a ∈ X → a ∈ secant a b := fun ha =>
    Finset.mem_filter.mpr ⟨ha, by ring⟩
  have hright_mem : ∀ {a b : ℝ}, b ∈ X → b ∈ secant a b := fun hb =>
    Finset.mem_filter.mpr ⟨hb, by ring⟩
  have hsecant_eq : ∀ {a b u v : ℝ}, a ≠ b → u ≠ v →
      u ∈ secant a b → v ∈ secant a b → secant u v = secant a b := by
    intro a b u v hab huv hu hv
    ext t; dsimp only [secant]; simp only [Finset.mem_filter]
    exact and_congr_right fun _ =>
      secant_eq_iff f hab huv (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hcard_le4 : ∀ {a b : ℝ}, a ≠ b → (secant a b).card ≤ 4 := by
    intro a b hab
    by_contra hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (secant a b).card by omega)
    let A : Finset ℝ² := T.image (fun t => !₂[t, f t])
    have hAU : (A : Set ℝ²) ⊆ (U : Set ℝ²) := by
      intro p hp
      obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact Finset.mem_coe.mpr (hWU (hgraph t (Finset.mem_filter.mp (hTsub htT)).1))
    have hAncard : (A : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_coe_finset]
      dsimp only [A]
      rw [Finset.card_image_of_injOn (fun _ _ _ _ h => congrArg (fun p : ℝ² => p 0) h), hTcard]
    have hcol : Collinear ℝ (A : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨!₂[a, f a], !₂[b - a, f b - f a], fun p hp => ?_⟩
      obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      have ht : (b - a) * (f t - f a) = (f b - f a) * (t - a) :=
        (Finset.mem_filter.mp (hTsub htT)).2
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      refine ⟨(t - a) / (b - a), ?_⟩
      rw [vadd_eq_add]
      ext i; fin_cases i
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change t = (t - a) / (b - a) * (b - a) + a
        rw [div_mul_cancel₀ _ hba]; ring
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change f t = (t - a) / (b - a) * (f b - f a) + f a
        have hdiv : (b - a) * ((t - a) / (b - a)) = t - a := mul_div_cancel₀ _ hba
        have hmul : (b - a) * ((t - a) / (b - a) * (f b - f a) + f a) = (b - a) * f t := by
          linear_combination (f b - f a) * hdiv - ht
        exact (mul_left_cancel₀ hba hmul).symm
    exact hnc (A : Set ℝ²) hAU (Finset.finite_toSet A) hAncard hcol
  let P : Finset (ℝ × ℝ) :=
    (X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧ 4 ≤ (secant ab.1 ab.2).card)
  let E : Finset (ℝ × ℝ) :=
    (X ×ˢ X).filter (fun e => e.1 < e.2 ∧ (secant e.1 e.2).card = 4 ∧
      ∀ t ∈ secant e.1 e.2, e.1 ≤ t ∧ t ≤ e.2)
  let M : ℝ × ℝ → Finset ℝ := fun e => ((secant e.1 e.2).erase e.1).erase e.2
  let y : ℝ × ℝ → ℝ := fun e => if h : (M e).Nonempty then (M e).min' h else 0
  let z : ℝ × ℝ → ℝ := fun e => if h : (M e).Nonempty then (M e).max' h else 0
  have hedge_info : ∀ e ∈ E,
      y e ∈ X ∧ z e ∈ X ∧ e.1 < y e ∧ y e < z e ∧ z e < e.2 ∧
      (∀ t ∈ ({y e, z e} : Finset ℝ),
        (e.2 - e.1) * (f t - f e.1) = (f e.2 - f e.1) * (t - e.1)) ∧
      ({e.1, y e, z e, e.2} : Finset ℝ) = secant e.1 e.2 := by
    intro e he
    obtain ⟨heXX, hlt, hcard4, hbounds⟩ := Finset.mem_filter.mp he
    obtain ⟨he1X, he2X⟩ := Finset.mem_product.mp heXX
    have he1S : e.1 ∈ secant e.1 e.2 := hleft_mem he1X
    have he2S : e.2 ∈ secant e.1 e.2 := hright_mem he2X
    have hMcard : (M e).card = 2 := by
      have h1 := Finset.card_erase_of_mem he1S
      have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hlt, he2S⟩)
      dsimp only [M]; omega
    have hMne : (M e).Nonempty := Finset.card_pos.mp (by omega)
    have hy_eq : y e = (M e).min' hMne := dif_pos hMne
    have hz_eq : z e = (M e).max' hMne := dif_pos hMne
    have hyM : y e ∈ M e := by rw [hy_eq]; exact (M e).min'_mem hMne
    have hzM : z e ∈ M e := by rw [hz_eq]; exact (M e).max'_mem hMne
    obtain ⟨_, hyE1⟩ := Finset.mem_erase.mp hyM
    obtain ⟨hy_ne1, hyS⟩ := Finset.mem_erase.mp hyE1
    obtain ⟨hz_ne2, hzE1⟩ := Finset.mem_erase.mp hzM
    obtain ⟨_, hzS⟩ := Finset.mem_erase.mp hzE1
    have hy_lt_z : y e < z e := by rw [hy_eq, hz_eq]; exact min'_lt_max' (by omega) hMne
    have he1_lt_y : e.1 < y e := lt_of_le_of_ne (hbounds (y e) hyS).1 hy_ne1.symm
    have hz_lt_e2 : z e < e.2 := lt_of_le_of_ne (hbounds (z e) hzS).2 hz_ne2
    refine ⟨(Finset.mem_filter.mp hyS).1, (Finset.mem_filter.mp hzS).1,
      he1_lt_y, hy_lt_z, hz_lt_e2, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (Finset.mem_filter.mp hyS).2
      · exact (Finset.mem_filter.mp hzS).2
    · refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      · have h1 : e.1 ∉ ({y e, z e, e.2} : Finset ℝ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h) <;> linarith
        have h2 : y e ∉ ({z e, e.2} : Finset ℝ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> linarith
        have h3 : z e ∉ ({e.2} : Finset ℝ) := by
          simp only [Finset.mem_singleton]; exact ne_of_lt hz_lt_e2
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_singleton, hcard4]
  let φ : ℝ × ℝ → ℝ × ℝ := fun ab =>
    if h : (secant ab.1 ab.2).Nonempty then
      ((secant ab.1 ab.2).min' h, (secant ab.1 ab.2).max' h)
    else (0, 0)
  have hmaps : (P : Set (ℝ × ℝ)).MapsTo φ E := by
    intro ab habP
    obtain ⟨_, hne, hge4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp habP)
    have hcard4 : (secant ab.1 ab.2).card = 4 := le_antisymm (hcard_le4 hne) hge4
    have hsne : (secant ab.1 ab.2).Nonempty := Finset.card_pos.mp (by omega)
    let u := (secant ab.1 ab.2).min' hsne
    let v := (secant ab.1 ab.2).max' hsne
    have huS : u ∈ secant ab.1 ab.2 := (secant ab.1 ab.2).min'_mem hsne
    have hvS : v ∈ secant ab.1 ab.2 := (secant ab.1 ab.2).max'_mem hsne
    have huv : u < v := min'_lt_max' (by omega) hsne
    have hseq : secant u v = secant ab.1 ab.2 := hsecant_eq hne (ne_of_lt huv) huS hvS
    have hphi : φ ab = (u, v) := dif_pos hsne
    rw [Finset.mem_coe, hphi]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp huS).1, (Finset.mem_filter.mp hvS).1⟩, huv,
      by rw [hseq, hcard4], fun t ht => ?_⟩
    rw [hseq] at ht
    exact ⟨(secant ab.1 ab.2).min'_le t ht, (secant ab.1 ab.2).le_max' t ht⟩
  have hfiber : ∀ e ∈ E, P.filter (fun ab => φ ab = e) = (secant e.1 e.2).offDiag := by
    intro e he
    obtain ⟨heXX, hlt, hcard4, hbounds⟩ := Finset.mem_filter.mp he
    obtain ⟨he1X, he2X⟩ := Finset.mem_product.mp heXX
    ext ab
    rw [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨habP, hphi⟩
      obtain ⟨habXX, hne, hge4⟩ := Finset.mem_filter.mp habP
      obtain ⟨haX, hbX⟩ := Finset.mem_product.mp habXX
      have hsne : (secant ab.1 ab.2).Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [φ] at hphi
      rw [dif_pos hsne] at hphi
      have he1S : e.1 ∈ secant ab.1 ab.2 := by
        rw [← congrArg Prod.fst hphi]; exact (secant ab.1 ab.2).min'_mem hsne
      have he2S : e.2 ∈ secant ab.1 ab.2 := by
        rw [← congrArg Prod.snd hphi]; exact (secant ab.1 ab.2).max'_mem hsne
      rw [hsecant_eq hne (ne_of_lt hlt) he1S he2S]
      exact ⟨hleft_mem haX, hright_mem hbX, hne⟩
    · rintro ⟨haS, hbS, hne⟩
      have hseq : secant ab.1 ab.2 = secant e.1 e.2 :=
        hsecant_eq (ne_of_lt hlt) hne haS hbS
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp hbS).1⟩,
        hne, by rw [hseq, hcard4]⟩, ?_⟩
      have hsne : (secant ab.1 ab.2).Nonempty := ⟨ab.1, hleft_mem (Finset.mem_filter.mp haS).1⟩
      dsimp only [φ]
      rw [dif_pos hsne]
      exact Prod.ext
        (le_antisymm ((secant ab.1 ab.2).min'_le e.1 (by rw [hseq]; exact hleft_mem he1X))
          (hbounds _ (by rw [← hseq]; exact (secant ab.1 ab.2).min'_mem hsne)).1)
        (le_antisymm (hbounds _ (by rw [← hseq]; exact (secant ab.1 ab.2).max'_mem hsne)).2
          ((secant ab.1 ab.2).le_max' e.2 (by rw [hseq]; exact hright_mem he2X)))
  have hcount : P.card = 12 * E.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ e ∈ E, (P.filter (fun ab => φ ab = e)).card
        = ∑ _e ∈ E, 12 := Finset.sum_congr rfl fun e he => by
            have h1 := Finset.offDiag_card (s := secant e.1 e.2)
            rw [(Finset.mem_filter.mp he).2.2.1] at h1
            rw [hfiber e he]; omega
      _ = E.card * 12 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 12 * E.card := by ring
  refine ⟨E, y, z, Finset.filter_subset _ _, hcount,
    fun e he => by
      obtain ⟨hyX, hzX, h1, h2, h3, hline, _⟩ := hedge_info e he
      exact ⟨hyX, hzX, h1, h2, h3, hline⟩, ?_⟩
  intro e he d hd hed
  by_contra hgt
  obtain ⟨u, huI, v, hvI, huv⟩ := Finset.one_lt_card.mp
    (show 1 < (({e.1, y e, z e, e.2} : Finset ℝ) ∩ {d.1, y d, z d, d.2}).card by omega)
  obtain ⟨huE, huD⟩ := Finset.mem_inter.mp huI
  obtain ⟨hvE, hvD⟩ := Finset.mem_inter.mp hvI
  rw [(hedge_info e he).2.2.2.2.2.2] at huE hvE
  rw [(hedge_info d hd).2.2.2.2.2.2] at huD hvD
  obtain ⟨heXX, helte, _, hbe⟩ := Finset.mem_filter.mp he
  obtain ⟨hdXX, hdltd, _, hbd⟩ := Finset.mem_filter.mp hd
  have hseq : secant e.1 e.2 = secant d.1 d.2 :=
    (hsecant_eq (ne_of_lt helte) huv huE hvE).symm.trans
      (hsecant_eq (ne_of_lt hdltd) huv huD hvD)
  have h1 : e.1 = d.1 := le_antisymm
    (hbe d.1 (by rw [hseq]; exact hleft_mem (Finset.mem_product.mp hdXX).1)).1
    (hbd e.1 (by rw [← hseq]; exact hleft_mem (Finset.mem_product.mp heXX).1)).1
  have h2 : e.2 = d.2 := le_antisymm
    (hbd e.2 (by rw [← hseq]; exact hright_mem (Finset.mem_product.mp heXX).2)).2
    (hbe d.2 (by rw [hseq]; exact hright_mem (Finset.mem_product.mp hdXX).2)).2
  exact hed (Prod.ext h1 h2)
