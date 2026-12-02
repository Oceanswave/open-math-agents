import OMAStatements.S_arxiv_2008_08510
import Mathlib

-- Credit: @Oceanswave

namespace OMA.P_arxiv_2008_08510

open Filter Set
open scoped Topology

private lemma exists_neg_right {f : ℝ → ℝ} {d x u : ℝ} (hd : HasDerivAt f d x)
    (hfx : f x = 0) (hd_neg : d < 0) (hxu : x < u) :
    ∃ y ∈ Ioo x u, f y < 0 := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (f (x + t) - f x) < 0 :=
    hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd_neg)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (u - x) := Ioo_mem_nhdsGT (sub_pos.mpr hxu)
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  rw [hfx, sub_zero, smul_eq_mul] at ht1
  refine ⟨x + t, ⟨by linarith [ht2.1], by linarith [ht2.2]⟩, ?_⟩
  have hmul : t * (t⁻¹ * f (x + t)) < 0 := mul_neg_of_pos_of_neg ht2.1 ht1
  rwa [mul_inv_cancel_left₀ ht2.1.ne'] at hmul

private lemma exists_pos_left {f : ℝ → ℝ} {d x l : ℝ} (hd : HasDerivAt f d x)
    (hfx : f x = 0) (hd_neg : d < 0) (hlx : l < x) :
    ∃ y ∈ Ioo l x, 0 < f y := by
  have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (f (x + t) - f x) < 0 :=
    hd.tendsto_slope_zero_left.eventually (Iio_mem_nhds hd_neg)
  have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (l - x) 0 := Ioo_mem_nhdsLT (sub_neg.mpr hlx)
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  rw [hfx, sub_zero, smul_eq_mul] at ht1
  refine ⟨x + t, ⟨by linarith [ht2.1], by linarith [ht2.2]⟩, ?_⟩
  have hmul : 0 < t * (t⁻¹ * f (x + t)) := mul_pos_of_neg_of_neg ht2.2 ht1
  rwa [mul_inv_cancel_left₀ ht2.2.ne] at hmul

private lemma no_two_roots {b : ℝ} {f : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 f (Ioo 0 b))
    (hneg : ∀ x ∈ Ioo 0 b, f x = 0 → deriv f x < 0) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Ioo 0 b) (hf₁ : f x₁ = 0) (hx₂ : x₂ ∈ Ioo 0 b) (hf₂ : f x₂ = 0)
    (hlt : x₁ < x₂) : False := by
  have hd₁ : HasDerivAt f (deriv f x₁) x₁ :=
    ((hcd.differentiableOn_one x₁ hx₁).differentiableAt (isOpen_Ioo.mem_nhds hx₁)).hasDerivAt
  obtain ⟨a, ha, hfa⟩ := exists_neg_right hd₁ hf₁ (hneg x₁ hx₁ hf₁) hlt
  let s : Set ℝ := Icc a x₂ ∩ f ⁻¹' Ici 0
  have hsub : Icc a x₂ ⊆ Ioo 0 b := fun y hy =>
    ⟨lt_of_lt_of_le (hx₁.1.trans ha.1) hy.1, lt_of_le_of_lt hy.2 hx₂.2⟩
  have hs_closed : IsClosed s :=
    (hcd.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hs_ne : s.Nonempty := ⟨x₂, ⟨ha.2.le, le_rfl⟩, by change 0 ≤ f x₂; rw [hf₂]⟩
  have hs_bdd : BddBelow s := ⟨a, fun y hy => hy.1.1⟩
  let m : ℝ := sInf s
  have hm_mem : m ∈ s := hs_closed.csInf_mem hs_ne hs_bdd
  have ham : a < m := lt_of_le_of_ne hm_mem.1.1 fun heq => by
    have h0 : 0 ≤ f m := hm_mem.2
    rw [← heq] at h0
    linarith
  have hm_Ioo : m ∈ Ioo 0 b := hsub hm_mem.1
  have hf_neg : ∀ y ∈ Ioo a m, f y < 0 := by
    intro y hy
    have hnot : y ∉ s := notMem_of_lt_csInf hy.2 hs_bdd
    by_contra hge
    push Not at hge
    exact hnot ⟨⟨hy.1.le, hy.2.le.trans hm_mem.1.2⟩, hge⟩
  have hfm : f m = 0 := by
    apply le_antisymm _ hm_mem.2
    by_contra hpos
    push Not at hpos
    have hcm : ContinuousAt f m := hcd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hm_Ioo)
    have h1 : ∀ᶠ y in 𝓝[<] m, 0 < f y :=
      (hcm.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hpos)
    have h2 : ∀ᶠ y in 𝓝[<] m, y ∈ Ioo a m := Ioo_mem_nhdsLT ham
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    linarith [hf_neg y hy2]
  have hdm : HasDerivAt f (deriv f m) m :=
    ((hcd.differentiableOn_one m hm_Ioo).differentiableAt (isOpen_Ioo.mem_nhds hm_Ioo)).hasDerivAt
  obtain ⟨y, hy, hfy⟩ := exists_pos_left hdm hfm (hneg m hm_Ioo hfm) ham
  linarith [hf_neg y hy]

end OMA.P_arxiv_2008_08510

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hcd _ _ ⟨x₀, hx₀, hfx₀⟩ hneg
  refine ⟨x₀, ⟨hx₀, hfx₀⟩, fun y ⟨hy, hfy⟩ => ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · exact (OMA.P_arxiv_2008_08510.no_two_roots hcd hneg hy hfy hx₀ hfx₀ hlt).elim
  · rfl
  · exact (OMA.P_arxiv_2008_08510.no_two_roots hcd hneg hx₀ hfx₀ hy hfy hgt).elim
