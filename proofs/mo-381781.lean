import OMAStatements.S_mo_381781

-- Credit: @Oceanswave

/-!
# Disproof of mo-381781: A Convex Finite Union of Disjoint-Interior Zonogons Must Be a Zonogon

Suppose a convex set `P ⊆ ℝ²` with nonempty interior is covered by finitely many zonogons
`Q₁, ..., Qₙ` with pairwise disjoint interiors.

1. Since each `Qᵢ` is the convex hull of a finite set `Sᵢ` and `P` is convex, `P` equals the
   convex hull of `⋃ i, Sᵢ`, so `P` is a convex polygon.
2. For any unit vector `u ∈ ℝ²` and `t ∈ ℝ`, let `sliceLen K u t` be the 1D Lebesgue measure of
   the slice `{s | t • u + s • u⊥ ∈ K}`. For `t` outside the finite set of extreme `u`-values of
   the `Qᵢ`, the boundary points of each slice are at most two endpoints, so disjoint interiors
   imply `sliceLen P u t = ∑ i, sliceLen (Q i) u t`.
3. Each `sliceLen K u` is concave on `[tmin, tmax]`, continuous on `(tmin, tmax)`, right-continuous
   at `tmin`, left-continuous at `tmax`, and zero outside `[tmin, tmax]`. Summing the jump
   discontinuities over all breakpoints yields
     `sliceLen P u tmin - sliceLen P u tmax = ∑ i, (sliceLen (Q i) u tmin_i - sliceLen (Q i) u tmax_i)`.
   Central symmetry of each `Qᵢ` forces every summand on the right to vanish, so opposite support
   faces of `P` have equal length in every direction `u`.
4. Writing `h(θ) = max_{p ∈ S} ⟨p, u(θ)⟩` and `g(θ) = h(θ) - h(θ + π)`, equal opposite face
   lengths make the vector `C(θ) = g(θ) u(θ) + d(θ) u(θ)⊥` locally constant on `ℝ`, hence constant
   `2c`. Thus `h(θ) = 2⟨c, u(θ)⟩ + h(θ + π)` for all `θ`, and Hahn–Banach separation yields
   `2 • c - x ∈ P` for all `x ∈ P`, contradicting `¬ IsZonogon P`.
-/

open MeasureTheory Filter Set OMA.S_mo_381781
open scoped Topology

noncomputable section

private def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

private def rot90 (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

private def pt (u : ℝ × ℝ) (t s : ℝ) : ℝ × ℝ := (t * u.1 - s * u.2, t * u.2 + s * u.1)

private def slice (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (t : ℝ) : Set ℝ := {s | pt u t s ∈ K}

private def sliceLen (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (t : ℝ) : ℝ :=
  (volume (slice K u t)).toReal

private def tmin (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) : ℝ :=
  S.inf' hS (fun p => dot p u)

private def tmax (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) : ℝ :=
  S.sup' hS (fun p => dot p u)

private lemma dot_add (p q u : ℝ × ℝ) : dot (p + q) u = dot p u + dot q u := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

private lemma dot_smul (c : ℝ) (p u : ℝ × ℝ) : dot (c • p) u = c * dot p u := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma dot_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) (u : ℝ × ℝ) :
    dot (∑ i ∈ s, f i) u = ∑ i ∈ s, dot (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih => rw [Finset.sum_insert ha, dot_add, ih, Finset.sum_insert ha]

private lemma dot_pt_u {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (t s : ℝ) :
    dot (pt u t s) u = t := by
  simp only [dot, pt]
  calc (t * u.1 - s * u.2) * u.1 + (t * u.2 + s * u.1) * u.2
      = t * (u.1 ^ 2 + u.2 ^ 2) := by ring
    _ = t := by rw [hu, mul_one]

private lemma dot_pt_rot90 {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (t s : ℝ) :
    dot (pt u t s) (rot90 u) = s := by
  simp only [dot, pt, rot90]
  calc (t * u.1 - s * u.2) * -u.2 + (t * u.2 + s * u.1) * u.1
      = s * (u.1 ^ 2 + u.2 ^ 2) := by ring
    _ = s := by rw [hu, mul_one]

private lemma pt_dot {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (p : ℝ × ℝ) :
    pt u (dot p u) (dot p (rot90 u)) = p := by
  ext
  · simp only [pt, dot, rot90]
    calc (p.1 * u.1 + p.2 * u.2) * u.1 - (p.1 * -u.2 + p.2 * u.1) * u.2
        = p.1 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      _ = p.1 := by rw [hu, mul_one]
  · simp only [pt, dot, rot90]
    calc (p.1 * u.1 + p.2 * u.2) * u.2 + (p.1 * -u.2 + p.2 * u.1) * u.1
        = p.2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      _ = p.2 := by rw [hu, mul_one]

private lemma pt_smul_add (u : ℝ × ℝ) (a b t₁ s₁ t₂ s₂ : ℝ) :
    a • pt u t₁ s₁ + b • pt u t₂ s₂ = pt u (a * t₁ + b * t₂) (a * s₁ + b * s₂) := by
  ext <;> simp only [pt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

private lemma dot_mem_Icc {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (u : ℝ × ℝ)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ (S : Set (ℝ × ℝ))) :
    tmin S hS u ≤ dot p u ∧ dot p u ≤ tmax S hS u := by
  rw [Finset.mem_convexHull'] at hp
  obtain ⟨w, hw0, hw1, rfl⟩ := hp
  rw [dot_sum]
  simp_rw [dot_smul]
  constructor
  · calc tmin S hS u = ∑ y ∈ S, w y * tmin S hS u := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ y ∈ S, w y * dot y u :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (Finset.inf'_le _ hy) (hw0 y hy)
  · calc ∑ y ∈ S, w y * dot y u ≤ ∑ y ∈ S, w y * tmax S hS u :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p => dot p u) hy) (hw0 y hy)
      _ = tmax S hS u := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma tmin_lt_tmax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    tmin S hS u < tmax S hS u := by
  obtain ⟨p₀, hp₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp₀
  obtain ⟨r, hr, hball⟩ := hp₀
  have hu1 : |u.1| ≤ 1 := by nlinarith [sq_abs u.1, sq_nonneg u.2]
  have hu2 : |u.2| ≤ 1 := by nlinarith [sq_abs u.2, sq_nonneg u.1]
  have hplus : p₀ + (r / 2) • u ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : 0 < r / 2)]
    exact max_lt (by nlinarith) (by nlinarith)
  have hminus : p₀ + (-(r / 2)) • u ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Real.dist_eq, add_sub_cancel_left, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < r / 2)]
    exact max_lt (by nlinarith) (by nlinarith)
  have h1 := (dot_mem_Icc hS u hminus).1
  have h2 := (dot_mem_Icc hS u hplus).2
  have hdotu : dot u u = 1 := by simp only [dot]; nlinarith
  rw [dot_add, dot_smul, hdotu] at h1 h2
  linarith

private lemma slice_empty_of_not_mem {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {t : ℝ}
    (ht : t < tmin S hS u ∨ tmax S hS u < t) :
    slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t = ∅ := by
  ext s
  simp only [slice, mem_empty_iff_false, iff_false]
  intro hs
  have h := dot_mem_Icc hS u hs
  rw [dot_pt_u hu] at h
  rcases ht with hlt | hgt <;> linarith

private lemma slice_nonempty {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {t : ℝ}
    (ht : t ∈ Icc (tmin S hS u) (tmax S hS u)) :
    (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t).Nonempty := by
  obtain ⟨p₁, hp₁S, hp₁⟩ := Finset.exists_mem_eq_inf' hS (fun p => dot p u)
  obtain ⟨p₂, hp₂S, hp₂⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p u)
  have hp₁K : p₁ ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := subset_convexHull ℝ _ hp₁S
  have hp₂K : p₂ ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := subset_convexHull ℝ _ hp₂S
  by_cases heq : tmin S hS u = tmax S hS u
  · refine ⟨dot p₁ (rot90 u), ?_⟩
    have ht1 : dot p₁ u = t := by
      dsimp only [tmin, tmax] at *
      linarith [ht.1, ht.2, hp₁]
    simp only [slice]
    change pt u t (dot p₁ (rot90 u)) ∈ convexHull ℝ (S : Set (ℝ × ℝ))
    rwa [← ht1, pt_dot hu]
  · have hlt : tmin S hS u < tmax S hS u := lt_of_le_of_ne (ht.1.trans ht.2) heq
    let lam : ℝ := (t - tmin S hS u) / (tmax S hS u - tmin S hS u)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le
    have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 _)
    let q : ℝ × ℝ := (1 - lam) • p₁ + lam • p₂
    have hqK : q ∈ convexHull ℝ (S : Set (ℝ × ℝ)) :=
      convex_convexHull ℝ _ hp₁K hp₂K (by linarith) hlam0 (by ring)
    have hqu : dot q u = t := by
      rw [dot_add, dot_smul, dot_smul, ← hp₁, ← hp₂]
      dsimp only [lam, tmin, tmax]
      have hne : tmax S hS u - tmin S hS u ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      dsimp only [tmin, tmax] at hne
      field_simp [hne]
      ring
    refine ⟨dot q (rot90 u), ?_⟩
    change pt u t (dot q (rot90 u)) ∈ convexHull ℝ (S : Set (ℝ × ℝ))
    rwa [← hqu, pt_dot hu]

private lemma slice_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (u : ℝ × ℝ) (t : ℝ) :
    Convex ℝ (slice K u t) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  change pt u t (a * s₁ + b * s₂) ∈ K
  have h : pt u t (a * s₁ + b * s₂) = a • pt u t s₁ + b • pt u t s₂ := by
    rw [pt_smul_add, ← add_mul, hab, one_mul]
  rw [h]
  exact hK hs₁ hs₂ ha hb hab

private lemma slice_isCompact {S : Finset (ℝ × ℝ)} (_hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (t : ℝ) :
    IsCompact (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t) := by
  have hK : IsCompact (convexHull ℝ (S : Set (ℝ × ℝ))) := S.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed {p : ℝ × ℝ | dot p u = t} :=
    isClosed_eq ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
      continuous_const
  have hcont : Continuous (fun p : ℝ × ℝ => dot p (rot90 u)) :=
    (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  have himg : slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t =
      (fun p : ℝ × ℝ => dot p (rot90 u)) '' (convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {p | dot p u = t}) := by
    ext s
    constructor
    · intro hs
      exact ⟨pt u t s, ⟨hs, dot_pt_u hu t s⟩, dot_pt_rot90 hu t s⟩
    · rintro ⟨p, ⟨hpK, hpu⟩, rfl⟩
      change pt u t (dot p (rot90 u)) ∈ convexHull ℝ (S : Set (ℝ × ℝ))
      rwa [← hpu, pt_dot hu]
  rw [himg]
  exact (hK.inter_right hclosed).image hcont

private lemma slice_eq_Icc {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {t : ℝ}
    (ht : t ∈ Icc (tmin S hS u) (tmax S hS u)) :
    slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t =
      Icc (sInf (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t))
          (sSup (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t)) := by
  set A := slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t
  have hne : A.Nonempty := slice_nonempty hS hu ht
  have hcomp : IsCompact A := slice_isCompact hS hu t
  have hconv : Convex ℝ A := slice_convex (convex_convexHull ℝ _) u t
  have hinf : sInf A ∈ A := by
    have h := csInf_mem_closure hne hcomp.bddBelow
    rwa [hcomp.isClosed.closure_eq] at h
  have hsup : sSup A ∈ A := by
    have h := csSup_mem_closure hne hcomp.bddAbove
    rwa [hcomp.isClosed.closure_eq] at h
  refine le_antisymm ?_ (hconv.ordConnected.out hinf hsup)
  intro s hs
  exact ⟨csInf_le hcomp.bddBelow hs, le_csSup hcomp.bddAbove hs⟩

private lemma sliceLen_eq_sSup_sub_sInf {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {t : ℝ}
    (ht : t ∈ Icc (tmin S hS u) (tmax S hS u)) :
    sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u t =
      sSup (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t) -
      sInf (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t) := by
  set A := slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t
  have hne : A.Nonempty := slice_nonempty hS hu ht
  have hcomp : IsCompact A := slice_isCompact hS hu t
  have hle : sInf A ≤ sSup A := by
    obtain ⟨s, hs⟩ := hne
    exact (csInf_le hcomp.bddBelow hs).trans (le_csSup hcomp.bddAbove hs)
  rw [sliceLen, slice_eq_Icc hS hu ht, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private lemma sliceLen_concave {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ConcaveOn ℝ (Icc (tmin S hS u) (tmax S hS u))
      (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u) := by
  refine ⟨convex_Icc _ _, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
  have ht : a * t₁ + b * t₂ ∈ Icc (tmin S hS u) (tmax S hS u) :=
    convex_Icc _ _ ht₁ ht₂ ha hb hab
  set K := convexHull ℝ (S : Set (ℝ × ℝ))
  have hcomp₁ := slice_isCompact hS hu t₁
  have hcomp₂ := slice_isCompact hS hu t₂
  have hcomp := slice_isCompact hS hu (a * t₁ + b * t₂)
  have hne₁ := slice_nonempty hS hu ht₁
  have hne₂ := slice_nonempty hS hu ht₂
  have hinf₁ : sInf (slice K u t₁) ∈ slice K u t₁ := by
    have h := csInf_mem_closure hne₁ hcomp₁.bddBelow
    rwa [hcomp₁.isClosed.closure_eq] at h
  have hsup₁ : sSup (slice K u t₁) ∈ slice K u t₁ := by
    have h := csSup_mem_closure hne₁ hcomp₁.bddAbove
    rwa [hcomp₁.isClosed.closure_eq] at h
  have hinf₂ : sInf (slice K u t₂) ∈ slice K u t₂ := by
    have h := csInf_mem_closure hne₂ hcomp₂.bddBelow
    rwa [hcomp₂.isClosed.closure_eq] at h
  have hsup₂ : sSup (slice K u t₂) ∈ slice K u t₂ := by
    have h := csSup_mem_closure hne₂ hcomp₂.bddAbove
    rwa [hcomp₂.isClosed.closure_eq] at h
  have hcomb_inf : a * sInf (slice K u t₁) + b * sInf (slice K u t₂) ∈ slice K u (a * t₁ + b * t₂) := by
    change pt u (a * t₁ + b * t₂) _ ∈ K
    rw [← pt_smul_add]
    exact convex_convexHull ℝ _ hinf₁ hinf₂ ha hb hab
  have hcomb_sup : a * sSup (slice K u t₁) + b * sSup (slice K u t₂) ∈ slice K u (a * t₁ + b * t₂) := by
    change pt u (a * t₁ + b * t₂) _ ∈ K
    rw [← pt_smul_add]
    exact convex_convexHull ℝ _ hsup₁ hsup₂ ha hb hab
  have h1 := csInf_le hcomp.bddBelow hcomb_inf
  have h2 := le_csSup hcomp.bddAbove hcomb_sup
  simp only [smul_eq_mul]
  rw [sliceLen_eq_sSup_sub_sInf hS hu ht₁, sliceLen_eq_sSup_sub_sInf hS hu ht₂,
    sliceLen_eq_sSup_sub_sInf hS hu ht]
  linarith

private lemma slice_interior_contains_Ioo {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {t : ℝ}
    (ht : t ∈ Ioo (tmin S hS u) (tmax S hS u)) :
    Ioo (sInf (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t))
        (sSup (slice (convexHull ℝ (S : Set (ℝ × ℝ))) u t)) ⊆
      slice (interior (convexHull ℝ (S : Set (ℝ × ℝ)))) u t := by
  set K := convexHull ℝ (S : Set (ℝ × ℝ))
  intro s hs
  change pt u t s ∈ interior K
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  obtain ⟨p_lo, hp_loS, hp_lo⟩ := Finset.exists_mem_eq_inf' hS (fun p => dot p u)
  obtain ⟨p_hi, hp_hiS, hp_hi⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p u)
  have hp_loK : p_lo ∈ K := subset_convexHull ℝ _ hp_loS
  have hp_hiK : p_hi ∈ K := subset_convexHull ℝ _ hp_hiS
  let t_lo := tmin S hS u
  let t_hi := tmax S hS u
  let s_lo := dot p_lo (rot90 u)
  let s_hi := dot p_hi (rot90 u)
  let a := sInf (slice K u t)
  let b := sSup (slice K u t)
  have ht_lo : t_lo < t := ht.1
  have ht_hi : t < t_hi := ht.2
  let d : ℝ := min (s - a) (b - s)
  have hd : 0 < d := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  let M : ℝ := max |s_lo - s| |s_hi - s| + 1
  have hM : 0 < M := by positivity
  let dt : ℝ := min (t - t_lo) (t_hi - t)
  have hdt : 0 < dt := lt_min (sub_pos.mpr ht_lo) (sub_pos.mpr ht_hi)
  let ε : ℝ := min (dt / 2) (min (d / 4) (dt * d / (4 * M)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε / 2, by positivity, fun q hq => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hq
  have hq1 : |q.1 - (pt u t s).1| < ε / 2 := (le_max_left _ _).trans_lt hq
  have hq2 : |q.2 - (pt u t s).2| < ε / 2 := (le_max_right _ _).trans_lt hq
  have hu1 : |u.1| ≤ 1 := by nlinarith [sq_abs u.1, sq_nonneg u.2]
  have hu2 : |u.2| ≤ 1 := by nlinarith [sq_abs u.2, sq_nonneg u.1]
  let t' := dot q u
  let s' := dot q (rot90 u)
  have ht'_err : |t' - t| < ε := by
    have heq : t' - t = (q.1 - (pt u t s).1) * u.1 + (q.2 - (pt u t s).2) * u.2 := by
      have := dot_pt_u hu t s
      simp only [t', dot] at this ⊢; linarith
    rw [heq]
    calc |(q.1 - (pt u t s).1) * u.1 + (q.2 - (pt u t s).2) * u.2|
        ≤ |(q.1 - (pt u t s).1) * u.1| + |(q.2 - (pt u t s).2) * u.2| := abs_add_le _ _
      _ = |q.1 - (pt u t s).1| * |u.1| + |q.2 - (pt u t s).2| * |u.2| := by rw [abs_mul, abs_mul]
      _ ≤ |q.1 - (pt u t s).1| * 1 + |q.2 - (pt u t s).2| * 1 := by gcongr
      _ < ε := by linarith
  have hs'_err : |s' - s| < ε := by
    have heq : s' - s = -(q.1 - (pt u t s).1) * u.2 + (q.2 - (pt u t s).2) * u.1 := by
      have := dot_pt_rot90 hu t s
      simp only [s', dot, rot90] at this ⊢; linarith
    rw [heq]
    calc |-(q.1 - (pt u t s).1) * u.2 + (q.2 - (pt u t s).2) * u.1|
        ≤ |-(q.1 - (pt u t s).1) * u.2| + |(q.2 - (pt u t s).2) * u.1| := abs_add_le _ _
      _ = |q.1 - (pt u t s).1| * |u.2| + |q.2 - (pt u t s).2| * |u.1| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |q.1 - (pt u t s).1| * 1 + |q.2 - (pt u t s).2| * 1 := by gcongr
      _ < ε := by linarith
  have hε1 : ε ≤ dt / 2 := min_le_left _ _
  have hε2 : ε ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ dt * d / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  rcases le_total t t' with hge | hle
  · let lam : ℝ := (t' - t) / (t_hi - t)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr ht_hi).le
    have hlam_lt : lam < 1 / 2 := by
      rw [div_lt_iff₀ (sub_pos.mpr ht_hi)]
      have h1 : t' - t < ε := (le_abs_self _).trans_lt ht'_err
      have h2 : dt ≤ t_hi - t := min_le_right _ _
      linarith
    have h1m : 1 / 2 < 1 - lam := by linarith
    let s₀ : ℝ := (s' - lam * s_hi) / (1 - lam)
    have hs₀_err : |s₀ - s| < d := by
      have heq : s₀ - s = ((s' - s) - lam * (s_hi - s)) / (1 - lam) := by
        dsimp only [s₀]; field_simp [ne_of_gt (by linarith : 0 < 1 - lam)]; ring
      rw [heq, abs_div, abs_of_pos (by linarith : 0 < 1 - lam)]
      rw [div_lt_iff₀ (by linarith : 0 < 1 - lam)]
      have htri : |(s' - s) - lam * (s_hi - s)| ≤ |s' - s| + lam * |s_hi - s| := by
        calc |(s' - s) - lam * (s_hi - s)|
            = |(s' - s) + (-(lam * (s_hi - s)))| := by ring_nf
          _ ≤ |s' - s| + |-(lam * (s_hi - s))| := abs_add_le _ _
          _ = |s' - s| + lam * |s_hi - s| := by rw [abs_neg, abs_mul, abs_of_nonneg hlam0]
      have hMhi : |s_hi - s| ≤ M := by
        dsimp only [M]; linarith [le_max_right |s_lo - s| |s_hi - s|]
      have hlamM : lam * |s_hi - s| ≤ d / 4 := by
        have h1 : lam ≤ ε / dt := by
          dsimp only [lam]
          have hnum : t' - t ≤ ε := (le_abs_self _).trans ht'_err.le
          calc (t' - t) / (t_hi - t) ≤ ε / (t_hi - t) :=
                div_le_div_of_nonneg_right hnum (sub_pos.mpr ht_hi).le
            _ ≤ ε / dt := div_le_div_of_nonneg_left hε.le hdt (min_le_right _ _)
        have h2 : ε / dt * M ≤ d / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdt]
          have h3 : ε * (4 * M) ≤ dt * d := (le_div_iff₀ (by positivity)).mp hε3
          linarith
        calc lam * |s_hi - s| ≤ (ε / dt) * M :=
              mul_le_mul h1 hMhi (abs_nonneg _) (by positivity)
          _ ≤ d / 4 := h2
      nlinarith
    have hs₀_mem : s₀ ∈ slice K u t := by
      rw [slice_eq_Icc hS hu ⟨ht.1.le, ht.2.le⟩]
      have h := abs_lt.mp hs₀_err
      exact ⟨by linarith [min_le_left (s - a) (b - s)], by linarith [min_le_right (s - a) (b - s)]⟩
    have hq_eq : q = lam • p_hi + (1 - lam) • pt u t s₀ := by
      rw [← pt_dot hu q, ← pt_dot hu (lam • p_hi + (1 - lam) • pt u t s₀)]
      congr 1
      · rw [dot_add, dot_smul, dot_smul, dot_pt_u hu, ← hp_hi]
        dsimp only [t', t_hi, lam, tmax]
        have hne : tmax S hS u - t ≠ 0 := ne_of_gt (sub_pos.mpr ht_hi)
        dsimp only [tmax] at hne
        field_simp [hne]
        ring
      · rw [dot_add, dot_smul, dot_smul, dot_pt_rot90 hu]
        dsimp only [s', s_hi, s₀]
        field_simp [ne_of_gt (by linarith : 0 < 1 - lam)]
        ring
    rw [hq_eq]
    exact convex_convexHull ℝ _ hp_hiK hs₀_mem hlam0 (by linarith) (by ring)
  · let lam : ℝ := (t - t') / (t - t_lo)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr ht_lo).le
    have hlam_lt : lam < 1 / 2 := by
      rw [div_lt_iff₀ (sub_pos.mpr ht_lo)]
      have h1 : t - t' < ε := by
        have := (abs_lt.mp ht'_err).1; linarith
      have h2 : dt ≤ t - t_lo := min_le_left _ _
      linarith
    have h1m : 1 / 2 < 1 - lam := by linarith
    let s₀ : ℝ := (s' - lam * s_lo) / (1 - lam)
    have hs₀_err : |s₀ - s| < d := by
      have heq : s₀ - s = ((s' - s) - lam * (s_lo - s)) / (1 - lam) := by
        dsimp only [s₀]; field_simp [ne_of_gt (by linarith : 0 < 1 - lam)]; ring
      rw [heq, abs_div, abs_of_pos (by linarith : 0 < 1 - lam)]
      rw [div_lt_iff₀ (by linarith : 0 < 1 - lam)]
      have htri : |(s' - s) - lam * (s_lo - s)| ≤ |s' - s| + lam * |s_lo - s| := by
        calc |(s' - s) - lam * (s_lo - s)|
            = |(s' - s) + (-(lam * (s_lo - s)))| := by ring_nf
          _ ≤ |s' - s| + |-(lam * (s_lo - s))| := abs_add_le _ _
          _ = |s' - s| + lam * |s_lo - s| := by rw [abs_neg, abs_mul, abs_of_nonneg hlam0]
      have hMlo : |s_lo - s| ≤ M := by
        dsimp only [M]; linarith [le_max_left |s_lo - s| |s_hi - s|]
      have hlamM : lam * |s_lo - s| ≤ d / 4 := by
        have h1 : lam ≤ ε / dt := by
          dsimp only [lam]
          have hnum : t - t' ≤ ε := by linarith [(abs_lt.mp ht'_err).1]
          calc (t - t') / (t - t_lo) ≤ ε / (t - t_lo) :=
                div_le_div_of_nonneg_right hnum (sub_pos.mpr ht_lo).le
            _ ≤ ε / dt := div_le_div_of_nonneg_left hε.le hdt (min_le_left _ _)
        have h2 : ε / dt * M ≤ d / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdt]
          have h3 : ε * (4 * M) ≤ dt * d := (le_div_iff₀ (by positivity)).mp hε3
          linarith
        calc lam * |s_lo - s| ≤ (ε / dt) * M :=
              mul_le_mul h1 hMlo (abs_nonneg _) (by positivity)
          _ ≤ d / 4 := h2
      nlinarith
    have hs₀_mem : s₀ ∈ slice K u t := by
      rw [slice_eq_Icc hS hu ⟨ht.1.le, ht.2.le⟩]
      have h := abs_lt.mp hs₀_err
      exact ⟨by linarith [min_le_left (s - a) (b - s)], by linarith [min_le_right (s - a) (b - s)]⟩
    have hq_eq : q = lam • p_lo + (1 - lam) • pt u t s₀ := by
      rw [← pt_dot hu q, ← pt_dot hu (lam • p_lo + (1 - lam) • pt u t s₀)]
      congr 1
      · rw [dot_add, dot_smul, dot_smul, dot_pt_u hu, ← hp_lo]
        dsimp only [t', t_lo, lam, tmin]
        have hne : t - tmin S hS u ≠ 0 := ne_of_gt (sub_pos.mpr ht_lo)
        dsimp only [tmin] at hne
        field_simp [hne]
        ring
      · rw [dot_add, dot_smul, dot_smul, dot_pt_rot90 hu]
        dsimp only [s', s_lo, s₀]
        field_simp [ne_of_gt (by linarith : 0 < 1 - lam)]
        ring
    rw [hq_eq]
    exact convex_convexHull ℝ _ hp_loK hs₀_mem hlam0 (by linarith) (by ring)

private lemma slice_min_face {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    let F := S.filter (fun p => dot p u = tmin S hS u)
    ∃ hF : F.Nonempty,
      slice (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u) =
        Icc (F.inf' hF (fun p => dot p (rot90 u))) (F.sup' hF (fun p => dot p (rot90 u))) := by
  classical
  intro F
  have hF : F.Nonempty := by
    obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_inf' hS (fun p => dot p u)
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp.symm⟩⟩
  refine ⟨hF, ?_⟩
  set a := F.inf' hF (fun p => dot p (rot90 u))
  set b := F.sup' hF (fun p => dot p (rot90 u))
  ext s
  constructor
  · intro hs
    change pt u (tmin S hS u) s ∈ convexHull ℝ (S : Set (ℝ × ℝ)) at hs
    rw [Finset.mem_convexHull'] at hs
    obtain ⟨w, hw0, hw1, hsum⟩ := hs
    have hdu : ∑ y ∈ S, w y * (dot y u - tmin S hS u) = 0 := by
      have h1 : dot (∑ y ∈ S, w y • y) u = tmin S hS u := by rw [hsum, dot_pt_u hu]
      rw [dot_sum] at h1
      simp_rw [dot_smul] at h1
      calc ∑ y ∈ S, w y * (dot y u - tmin S hS u)
          = (∑ y ∈ S, w y * dot y u) - (∑ y ∈ S, w y) * tmin S hS u := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by rw [h1, hw1, one_mul, sub_self]
    have hzero : ∀ y ∈ S, y ∉ F → w y = 0 := fun y hy hyF => by
      have hpos : 0 < dot y u - tmin S hS u := by
        have hge : tmin S hS u ≤ dot y u := Finset.inf'_le _ hy
        have hne : dot y u ≠ tmin S hS u := fun heq => hyF (Finset.mem_filter.mpr ⟨hy, heq⟩)
        exact sub_pos.mpr (lt_of_le_of_ne hge hne.symm)
      have hterm0 : w y * (dot y u - tmin S hS u) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
          mul_nonneg (hw0 z hz) (sub_nonneg.mpr (Finset.inf'_le _ hz))).mp hdu y hy
      exact (mul_eq_zero.mp hterm0).resolve_right hpos.ne'
    have hsum_F1 : ∑ y ∈ F, w y = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ S) fun y hy hyF => hzero y hy hyF
    have hdv : s = ∑ y ∈ F, w y * dot y (rot90 u) := by
      have h1 : dot (∑ y ∈ S, w y • y) (rot90 u) = s := by rw [hsum, dot_pt_rot90 hu]
      rw [dot_sum] at h1
      simp_rw [dot_smul] at h1
      rw [← h1]
      symm
      exact Finset.sum_subset (Finset.filter_subset _ S) fun y hy hyF => by
        rw [hzero y hy hyF, zero_mul]
    rw [hdv]
    refine ⟨?_, ?_⟩
    · calc a = ∑ y ∈ F, w y * a := by rw [← Finset.sum_mul, hsum_F1, one_mul]
        _ ≤ ∑ y ∈ F, w y * dot y (rot90 u) :=
            Finset.sum_le_sum fun y hy =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le _ hy)
                (hw0 y (Finset.filter_subset _ S hy))
    · calc ∑ y ∈ F, w y * dot y (rot90 u) ≤ ∑ y ∈ F, w y * b :=
            Finset.sum_le_sum fun y hy =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun p => dot p (rot90 u)) hy)
                (hw0 y (Finset.filter_subset _ S hy))
        _ = b := by rw [← Finset.sum_mul, hsum_F1, one_mul]
  · intro hs
    obtain ⟨pa, hpaF, hpa⟩ := Finset.exists_mem_eq_inf' hF (fun p => dot p (rot90 u))
    obtain ⟨pb, hpbF, hpb⟩ := Finset.exists_mem_eq_sup' hF (fun p => dot p (rot90 u))
    have hpaK : pa ∈ convexHull ℝ (S : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_filter.mp hpaF).1
    have hpbK : pb ∈ convexHull ℝ (S : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_filter.mp hpbF).1
    have hpa_u : dot pa u = tmin S hS u := (Finset.mem_filter.mp hpaF).2
    have hpb_u : dot pb u = tmin S hS u := (Finset.mem_filter.mp hpbF).2
    have hpa_s : a ∈ slice (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u) := by
      change pt u (tmin S hS u) a ∈ convexHull ℝ (S : Set (ℝ × ℝ))
      rwa [← hpa_u, show a = dot pa (rot90 u) from hpa, pt_dot hu]
    have hpb_s : b ∈ slice (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u) := by
      change pt u (tmin S hS u) b ∈ convexHull ℝ (S : Set (ℝ × ℝ))
      rwa [← hpb_u, show b = dot pb (rot90 u) from hpb, pt_dot hu]
    exact (slice_convex (convex_convexHull ℝ _) u (tmin S hS u)).ordConnected.out hpa_s hpb_s hs

private lemma sliceLen_tendsto_right_tmin {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    Tendsto (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u)
      (𝓝[>] (tmin S hS u))
      (𝓝 (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u))) := by
  classical
  set K := convexHull ℝ (S : Set (ℝ × ℝ))
  set t₀ := tmin S hS u
  set t₁ := tmax S hS u
  have ht01 : t₀ < t₁ := tmin_lt_tmax hS hint hu
  let F := S.filter (fun p => dot p u = t₀)
  obtain ⟨hF, hslice0⟩ := slice_min_face hS hu
  set a₀ := F.inf' hF (fun p => dot p (rot90 u))
  set b₀ := F.sup' hF (fun p => dot p (rot90 u))
  have hab0 : a₀ ≤ b₀ := by
    obtain ⟨p, hp⟩ := hF
    exact (Finset.inf'_le (f := fun p => dot p (rot90 u)) hp).trans
      (Finset.le_sup' (f := fun p => dot p (rot90 u)) hp)
  have hlen0 : sliceLen K u t₀ = b₀ - a₀ := by
    rw [sliceLen, hslice0, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab0)]
  have hSF : (S \ F).Nonempty := by
    obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p u)
    refine ⟨p, Finset.mem_sdiff.mpr ⟨hpS, fun hpF => ?_⟩⟩
    have h1 : dot p u = t₀ := (Finset.mem_filter.mp hpF).2
    have h2 : dot p u = t₁ := hp.symm
    linarith
  let gap : ℝ := (S \ F).inf' hSF (fun p => dot p u - t₀)
  have hgap : 0 < gap := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hpS := (Finset.mem_sdiff.mp hp).1
    have hpF := (Finset.mem_sdiff.mp hp).2
    have hge : t₀ ≤ dot p u := Finset.inf'_le _ hpS
    have hne : dot p u ≠ t₀ := fun h => hpF (Finset.mem_filter.mpr ⟨hpS, h⟩)
    exact sub_pos.mpr (lt_of_le_of_ne hge hne.symm)
  let M : ℝ := S.sup' hS (fun p => |dot p (rot90 u)|) + |a₀| + |b₀| + 1
  have hM : 0 < M := by
    have h0 : 0 ≤ S.sup' hS (fun p => |dot p (rot90 u)|) := by
      obtain ⟨p, hp⟩ := hS
      exact (abs_nonneg _).trans (Finset.le_sup' (f := fun p => |dot p (rot90 u)|) hp)
    linarith [abs_nonneg a₀, abs_nonneg b₀]
  have hlow : ∀ t ∈ Ioo t₀ t₁,
      (1 - (t - t₀) / (t₁ - t₀)) * (b₀ - a₀) ≤ sliceLen K u t := fun t ht => by
    let lam : ℝ := (t - t₀) / (t₁ - t₀)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1.le) (sub_pos.mpr ht01).le
    have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr ht01)).mpr (sub_le_sub_right ht.2.le _)
    have ht_eq : (1 - lam) • t₀ + lam • t₁ = t := by
      simp only [smul_eq_mul, lam]
      field_simp [ne_of_gt (sub_pos.mpr ht01)]
      ring
    have h1m0 : 0 ≤ 1 - lam := by linarith
    have hconc := (sliceLen_concave hS hu).2 (left_mem_Icc.mpr ht01.le) (right_mem_Icc.mpr ht01.le)
      h1m0 hlam0 (by ring)
    rw [ht_eq, smul_eq_mul, smul_eq_mul, hlen0] at hconc
    have hnn : 0 ≤ sliceLen K u t₁ := ENNReal.toReal_nonneg
    nlinarith
  have hhigh : ∀ t ∈ Ioo t₀ t₁,
      sliceLen K u t ≤ (b₀ - a₀) + (4 * M / gap) * (t - t₀) := fun t ht => by
    have hmem_bdd : ∀ s ∈ slice K u t,
        a₀ - (2 * M / gap) * (t - t₀) ≤ s ∧ s ≤ b₀ + (2 * M / gap) * (t - t₀) := by
      intro s hs
      change pt u t s ∈ convexHull ℝ (S : Set (ℝ × ℝ)) at hs
      rw [Finset.mem_convexHull'] at hs
      obtain ⟨w, hw0, hw1, hsum⟩ := hs
      let W : ℝ := ∑ y ∈ S \ F, w y
      have hF_sub : F ⊆ S := Finset.filter_subset _ S
      have hdisj : Disjoint F (S \ F) := disjoint_sdiff_self_right
      have hunion : F ∪ (S \ F) = S := Finset.union_sdiff_of_subset hF_sub
      have hW0 : 0 ≤ W := Finset.sum_nonneg fun y hy => hw0 y (Finset.sdiff_subset hy)
      have hWF : ∑ y ∈ F, w y = 1 - W := by
        have h := Finset.sum_union hdisj (f := w)
        rw [hunion, hw1] at h
        linarith
      have hW_le : W ≤ (t - t₀) / gap := by
        rw [le_div_iff₀ hgap]
        have htu : t - t₀ = ∑ y ∈ S, w y * (dot y u - t₀) := by
          have h1 : dot (∑ y ∈ S, w y • y) u = t := by rw [hsum, dot_pt_u hu]
          rw [dot_sum] at h1
          simp_rw [dot_smul] at h1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, h1]
        rw [htu, ← hunion, Finset.sum_union hdisj]
        have hF0 : ∑ y ∈ F, w y * (dot y u - t₀) = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [(Finset.mem_filter.mp hy).2, sub_self, mul_zero]
        rw [hF0, zero_add]
        calc W * gap = ∑ y ∈ S \ F, w y * gap := by rw [Finset.sum_mul]
          _ ≤ ∑ y ∈ S \ F, w y * (dot y u - t₀) :=
              Finset.sum_le_sum fun y hy =>
                mul_le_mul_of_nonneg_left (Finset.inf'_le (f := fun p => dot p u - t₀) hy)
                  (hw0 y (Finset.sdiff_subset hy))
      have hsv : s = (∑ y ∈ F, w y * dot y (rot90 u)) +
          ∑ y ∈ S \ F, w y * dot y (rot90 u) := by
        have h1 : dot (∑ y ∈ S, w y • y) (rot90 u) = s := by rw [hsum, dot_pt_rot90 hu]
        rw [dot_sum] at h1
        simp_rw [dot_smul] at h1
        conv_lhs => rw [← h1, ← hunion]
        rw [Finset.sum_union hdisj]
      have hMb : 0 ≤ M - b₀ ∧ M - b₀ ≤ 2 * M := by
        have : |b₀| ≤ M := by
          dsimp only [M]
          have h0 : 0 ≤ S.sup' hS (fun p => |dot p (rot90 u)|) := by
            obtain ⟨p, hp⟩ := hS
            exact (abs_nonneg _).trans (Finset.le_sup' (f := fun p => |dot p (rot90 u)|) hp)
          linarith [abs_nonneg a₀]
        constructor <;> linarith [le_abs_self b₀, neg_le_abs b₀]
      have hMa : 0 ≤ M + a₀ ∧ M + a₀ ≤ 2 * M := by
        have : |a₀| ≤ M := by
          dsimp only [M]
          have h0 : 0 ≤ S.sup' hS (fun p => |dot p (rot90 u)|) := by
            obtain ⟨p, hp⟩ := hS
            exact (abs_nonneg _).trans (Finset.le_sup' (f := fun p => |dot p (rot90 u)|) hp)
          linarith [abs_nonneg b₀]
        constructor <;> linarith [le_abs_self a₀, neg_le_abs a₀]
      have hy_bnd : ∀ y ∈ S \ F, -M ≤ dot y (rot90 u) ∧ dot y (rot90 u) ≤ M := fun y hy => by
        have hyS := Finset.sdiff_subset hy
        have hle : |dot y (rot90 u)| ≤ M := by
          dsimp only [M]
          linarith [Finset.le_sup' (f := fun p => |dot p (rot90 u)|) hyS,
            abs_nonneg a₀, abs_nonneg b₀]
        exact abs_le.mp hle
      rw [hsv]
      constructor
      · have h1 : (1 - W) * a₀ ≤ ∑ y ∈ F, w y * dot y (rot90 u) := by
          rw [← hWF, Finset.sum_mul]
          exact Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ hy) (hw0 y (hF_sub hy))
        have h2 : W * (-M) ≤ ∑ y ∈ S \ F, w y * dot y (rot90 u) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hy_bnd y hy).1 (hw0 y (Finset.sdiff_subset hy))
        have h3 : W * (M + a₀) ≤ (2 * M / gap) * (t - t₀) := by
          calc W * (M + a₀) ≤ ((t - t₀) / gap) * (2 * M) :=
                mul_le_mul hW_le hMa.2 hMa.1 (div_nonneg (sub_nonneg.mpr ht.1.le) hgap.le)
            _ = (2 * M / gap) * (t - t₀) := by ring
        linarith
      · have h1 : ∑ y ∈ F, w y * dot y (rot90 u) ≤ (1 - W) * b₀ := by
          rw [← hWF, Finset.sum_mul]
          exact Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun p => dot p (rot90 u)) hy) (hw0 y (hF_sub hy))
        have h2 : ∑ y ∈ S \ F, w y * dot y (rot90 u) ≤ W * M := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hy_bnd y hy).2 (hw0 y (Finset.sdiff_subset hy))
        have h3 : W * (M - b₀) ≤ (2 * M / gap) * (t - t₀) := by
          calc W * (M - b₀) ≤ ((t - t₀) / gap) * (2 * M) :=
                mul_le_mul hW_le hMb.2 hMb.1 (div_nonneg (sub_nonneg.mpr ht.1.le) hgap.le)
            _ = (2 * M / gap) * (t - t₀) := by ring
        linarith
    have hne := slice_nonempty hS hu ⟨ht.1.le, ht.2.le⟩
    have hinf : a₀ - (2 * M / gap) * (t - t₀) ≤ sInf (slice K u t) :=
      le_csInf hne fun s hs => (hmem_bdd s hs).1
    have hsup : sSup (slice K u t) ≤ b₀ + (2 * M / gap) * (t - t₀) :=
      csSup_le hne fun s hs => (hmem_bdd s hs).2
    rw [sliceLen_eq_sSup_sub_sInf hS hu ⟨ht.1.le, ht.2.le⟩]
    have h42 : (4 * M / gap) * (t - t₀) = 2 * ((2 * M / gap) * (t - t₀)) := by ring
    linarith
  have ht_lo_lim : Tendsto (fun t : ℝ => (1 - (t - t₀) / (t₁ - t₀)) * (b₀ - a₀))
      (𝓝[>] t₀) (𝓝 (sliceLen K u t₀)) := by
    rw [hlen0]
    have hc : Continuous (fun t : ℝ => (1 - (t - t₀) / (t₁ - t₀)) * (b₀ - a₀)) := by fun_prop
    simpa [sub_self, zero_div] using (hc.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
  have ht_hi_lim : Tendsto (fun t : ℝ => (b₀ - a₀) + (4 * M / gap) * (t - t₀))
      (𝓝[>] t₀) (𝓝 (sliceLen K u t₀)) := by
    rw [hlen0]
    have hc : Continuous (fun t : ℝ => (b₀ - a₀) + (4 * M / gap) * (t - t₀)) := by fun_prop
    simpa [sub_self] using (hc.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo_lim ht_hi_lim
    (mem_of_superset (Ioo_mem_nhdsGT ht01) hlow)
    (mem_of_superset (Ioo_mem_nhdsGT ht01) hhigh)

private lemma sliceLen_neg_dir (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (t : ℝ) :
    sliceLen K (-u) (-t) = sliceLen K u t := by
  have hpre : slice K (-u) (-t) = Neg.neg ⁻¹' (slice K u t) := by
    ext s
    simp only [slice, mem_preimage, pt, Prod.fst_neg, Prod.snd_neg]
    have heq : (-t * -u.1 - s * -u.2, -t * -u.2 + s * -u.1) =
        (t * u.1 - (-s) * u.2, t * u.2 + (-s) * u.1) := by ext <;> ring
    change (-t * -u.1 - s * -u.2, -t * -u.2 + s * -u.1) ∈ K ↔
      (t * u.1 - (-s) * u.2, t * u.2 + (-s) * u.1) ∈ K
    rw [heq]
  have hvol : volume (slice K (-u) (-t)) = volume (slice K u t) := by
    rw [hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding _
  simp only [sliceLen, hvol]

private lemma tmin_neg_dir {S : Finset (ℝ × ℝ)} (hS : S.Nonempty) (u : ℝ × ℝ) :
    tmin S hS (-u) = -tmax S hS u := by
  apply le_antisymm
  · obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p u)
    calc tmin S hS (-u) ≤ dot p (-u) := Finset.inf'_le _ hpS
      _ = -dot p u := by simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
      _ = -tmax S hS u := by dsimp only [tmax]; rw [← hp]
  · dsimp only [tmin]
    rw [Finset.le_inf'_iff]
    intro p hp
    have h : dot p u ≤ tmax S hS u := Finset.le_sup' (f := fun p => dot p u) hp
    have hd : dot p (-u) = -dot p u := by simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
    linarith

private lemma sliceLen_tendsto_left_tmax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    Tendsto (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u)
      (𝓝[<] (tmax S hS u))
      (𝓝 (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmax S hS u))) := by
  have hu' : (-u).1 ^ 2 + (-u).2 ^ 2 = 1 := by simp only [Prod.fst_neg, Prod.snd_neg]; nlinarith
  have h := sliceLen_tendsto_right_tmin hS hint hu'
  rw [tmin_neg_dir hS u] at h
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] (tmax S hS u)) (𝓝[>] (-tmax S hS u)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hx => Set.mem_Ioi.mpr (neg_lt_neg (Set.mem_Iio.mp hx))⟩
  have hcomp := h.comp hneg
  simpa only [Function.comp_def, sliceLen_neg_dir] using hcomp

private def rLim (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) (t : ℝ) : ℝ :=
  if t < tmin S hS u then 0
  else if t < tmax S hS u then sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u t
  else 0

private def lLim (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) (t : ℝ) : ℝ :=
  if t ≤ tmin S hS u then 0
  else if t ≤ tmax S hS u then sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u t
  else 0

private lemma tendsto_rLim {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (t : ℝ) :
    Tendsto (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u) (𝓝[>] t) (𝓝 (rLim S hS u t)) := by
  set K := convexHull ℝ (S : Set (ℝ × ℝ))
  have ht01 : tmin S hS u < tmax S hS u := tmin_lt_tmax hS hint hu
  by_cases h1 : t < tmin S hS u
  · simp only [rLim, if_pos h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with x hx
    dsimp only [sliceLen, K]
    rw [slice_empty_of_not_mem hS hu (Or.inl hx.2), measure_empty, ENNReal.toReal_zero]
  · push Not at h1
    by_cases h2 : t < tmax S hS u
    · simp only [rLim, if_neg (not_lt.mpr h1), if_pos h2]
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact sliceLen_tendsto_right_tmin hS hint hu
      · have hcont : ContinuousOn (sliceLen K u) (Ioo (tmin S hS u) (tmax S hS u)) := by
          have := (sliceLen_concave hS hu).continuousOn_interior
          rwa [interior_Icc] at this
        have hcat : ContinuousAt (sliceLen K u) t :=
          hcont.continuousAt (Ioo_mem_nhds h1' h2)
        exact hcat.tendsto.mono_left nhdsWithin_le_nhds
    · push Not at h2
      simp only [rLim, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxgt : tmax S hS u < x := lt_of_le_of_lt h2 hx
      dsimp only [sliceLen, K]
      rw [slice_empty_of_not_mem hS hu (Or.inr hxgt), measure_empty, ENNReal.toReal_zero]

private lemma tendsto_lLim {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (t : ℝ) :
    Tendsto (sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u) (𝓝[<] t) (𝓝 (lLim S hS u t)) := by
  set K := convexHull ℝ (S : Set (ℝ × ℝ))
  have ht01 : tmin S hS u < tmax S hS u := tmin_lt_tmax hS hint hu
  by_cases h1 : t ≤ tmin S hS u
  · simp only [lLim, if_pos h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxlt : x < tmin S hS u := lt_of_lt_of_le hx h1
    dsimp only [sliceLen, K]
    rw [slice_empty_of_not_mem hS hu (Or.inl hxlt), measure_empty, ENNReal.toReal_zero]
  · push Not at h1
    by_cases h2 : t ≤ tmax S hS u
    · simp only [lLim, if_neg (not_le.mpr h1), if_pos h2]
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact sliceLen_tendsto_left_tmax hS hint hu
      · have hcont : ContinuousOn (sliceLen K u) (Ioo (tmin S hS u) (tmax S hS u)) := by
          have := (sliceLen_concave hS hu).continuousOn_interior
          rwa [interior_Icc] at this
        have hcat : ContinuousAt (sliceLen K u) t :=
          hcont.continuousAt (Ioo_mem_nhds h1 h2')
        exact hcat.tendsto.mono_left nhdsWithin_le_nhds
    · push Not at h2
      simp only [lLim, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h2] with x hx
      dsimp only [sliceLen, K]
      rw [slice_empty_of_not_mem hS hu (Or.inr hx.1), measure_empty, ENNReal.toReal_zero]

private lemma sum_jump_eq {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hint : (interior (convexHull ℝ (S : Set (ℝ × ℝ)))).Nonempty)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    {B : Finset ℝ} (hminB : tmin S hS u ∈ B) (hmaxB : tmax S hS u ∈ B) :
    ∑ t ∈ B, (rLim S hS u t - lLim S hS u t) =
      sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u) -
      sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmax S hS u) := by
  have ht01 : tmin S hS u < tmax S hS u := tmin_lt_tmax hS hint hu
  have hsub : ({tmin S hS u, tmax S hS u} : Finset ℝ) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair ht01.ne]
    simp only [rLim, lLim, lt_irrefl, ↓reduceIte, ht01, not_lt.mpr ht01.le, le_refl,
      not_le.mpr ht01]
    ring
  · intro t _ htnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htnot
    rcases lt_or_gt_of_ne htnot.1 with hlt | hgt
    · simp [rLim, lLim, hlt, hlt.le]
    · rcases lt_or_gt_of_ne htnot.2 with hlt2 | hgt2
      · simp [rLim, lLim, not_lt.mpr hgt.le, hlt2, not_le.mpr hgt, hlt2.le]
      · simp [rLim, lLim, not_lt.mpr hgt.le, not_lt.mpr hgt2.le, not_le.mpr hgt, not_le.mpr hgt2]

private lemma sliceLen_endpoints_eq_of_symm {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hsym : IsCentrallySymmetric (convexHull ℝ (S : Set (ℝ × ℝ))))
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u) =
      sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmax S hS u) := by
  set K := convexHull ℝ (S : Set (ℝ × ℝ))
  obtain ⟨c, hc⟩ := hsym
  let cu := dot c u
  let cv := dot c (rot90 u)
  have hsum_t : tmin S hS u + tmax S hS u = 2 * cu := by
    obtain ⟨p₁, hp₁S, hp₁⟩ := Finset.exists_mem_eq_inf' hS (fun p => dot p u)
    obtain ⟨p₂, hp₂S, hp₂⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p u)
    have h1 := (dot_mem_Icc hS u (hc p₁ (subset_convexHull ℝ _ hp₁S))).2
    have h2 := (dot_mem_Icc hS u (hc p₂ (subset_convexHull ℝ _ hp₂S))).1
    have hd : ∀ p : ℝ × ℝ, dot ((2 : ℝ) • c - p) u = 2 * cu - dot p u := fun p => by
      simp only [cu, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hd, ← hp₁] at h1
    rw [hd, ← hp₂] at h2
    dsimp only [tmin, tmax] at *
    linarith
  have hpre : slice K u (tmax S hS u) = (fun s : ℝ => 2 * cv - s) ⁻¹' slice K u (tmin S hS u) := by
    ext s
    change pt u (tmax S hS u) s ∈ K ↔ pt u (tmin S hS u) (2 * cv - s) ∈ K
    have hrefl : (2 : ℝ) • c - pt u (tmax S hS u) s = pt u (tmin S hS u) (2 * cv - s) := by
      rw [← pt_dot hu ((2 : ℝ) • c - pt u (tmax S hS u) s)]
      congr 1
      · have : dot ((2 : ℝ) • c - pt u (tmax S hS u) s) u = 2 * cu - dot (pt u (tmax S hS u) s) u := by
          simp only [cu, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [this, dot_pt_u hu]; linarith
      · have : dot ((2 : ℝ) • c - pt u (tmax S hS u) s) (rot90 u) =
            2 * cv - dot (pt u (tmax S hS u) s) (rot90 u) := by
          simp only [cv, dot, rot90, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]
          ring
        rw [this, dot_pt_rot90 hu]
    have hback : (2 : ℝ) • c - pt u (tmin S hS u) (2 * cv - s) = pt u (tmax S hS u) s := by
      rw [← hrefl]; abel
    constructor
    · intro hs; rw [← hrefl]; exact hc _ hs
    · intro hs; rw [← hback]; exact hc _ hs
  have hvol : volume (slice K u (tmax S hS u)) = volume (slice K u (tmin S hS u)) := by
    rw [hpre]
    have hmeas : MeasurableSet (slice K u (tmin S hS u)) :=
      (slice_isCompact hS hu (tmin S hS u)).isClosed.measurableSet
    exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * cv)).measure_preimage
      hmeas.nullMeasurableSet
  simp only [sliceLen, hvol]

private lemma eventually_notMem_finset_nhdsGT (E : Finset ℝ) (t : ℝ) :
    ∀ᶠ x in 𝓝[>] t, x ∉ (E : Set ℝ) := by
  classical
  let E' := E.filter (fun y => t < y)
  by_cases hE' : E'.Nonempty
  · let m := E'.min' hE'
    have hlt : t < m := (Finset.mem_filter.mp (Finset.min'_mem E' hE')).2
    filter_upwards [Ioo_mem_nhdsGT hlt] with x hx hxE
    have hxE' : x ∈ E' := Finset.mem_filter.mpr ⟨hxE, hx.1⟩
    linarith [Finset.min'_le E' x hxE', hx.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hE'
    filter_upwards [self_mem_nhdsWithin] with x hx hxE
    have hxE' : x ∈ E' := Finset.mem_filter.mpr ⟨hxE, hx⟩
    rw [hE'] at hxE'
    exact Finset.notMem_empty x hxE'

private lemma eventually_notMem_finset_nhdsLT (E : Finset ℝ) (t : ℝ) :
    ∀ᶠ x in 𝓝[<] t, x ∉ (E : Set ℝ) := by
  classical
  let E' := E.filter (fun y => y < t)
  by_cases hE' : E'.Nonempty
  · let m := E'.max' hE'
    have hlt : m < t := (Finset.mem_filter.mp (Finset.max'_mem E' hE')).2
    filter_upwards [Ioo_mem_nhdsLT hlt] with x hx hxE
    have hxE' : x ∈ E' := Finset.mem_filter.mpr ⟨hxE, hx.2⟩
    linarith [Finset.le_max' E' x hxE', hx.1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hE'
    filter_upwards [self_mem_nhdsWithin] with x hx hxE
    have hxE' : x ∈ E' := Finset.mem_filter.mpr ⟨hxE, hx⟩
    rw [hE'] at hxE'
    exact Finset.notMem_empty x hxE'

private lemma centrallySymmetric_of_endpoints_eq {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (heq_all : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmin S hS u) =
        sliceLen (convexHull ℝ (S : Set (ℝ × ℝ))) u (tmax S hS u)) :
    IsCentrallySymmetric (convexHull ℝ (S : Set (ℝ × ℝ))) := by
  classical
  set P := convexHull ℝ (S : Set (ℝ × ℝ))
  let u : ℝ → ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ)
  let v : ℝ → ℝ × ℝ := fun θ => rot90 (u θ)
  have hu : ∀ θ, (u θ).1 ^ 2 + (u θ).2 ^ 2 = 1 := fun θ => Real.cos_sq_add_sin_sq θ
  let h : ℝ → ℝ := fun θ => tmax S hS (u θ)
  let F : ℝ → Finset (ℝ × ℝ) := fun θ => S.filter (fun p => dot p (u θ) = h θ)
  have hF : ∀ θ, (F θ).Nonempty := fun θ => by
    obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p (u θ))
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp.symm⟩⟩
  let a : ℝ → ℝ := fun θ => (F θ).inf' (hF θ) (fun p => dot p (v θ))
  let b : ℝ → ℝ := fun θ => (F θ).sup' (hF θ) (fun p => dot p (v θ))
  have hface_len : ∀ θ, sliceLen P (u θ) (h θ) = b θ - a θ := fun θ => by
    have hu' : (-u θ).1 ^ 2 + (-u θ).2 ^ 2 = 1 := by
      simp only [Prod.fst_neg, Prod.snd_neg, neg_sq]; exact hu θ
    obtain ⟨hF', hslice⟩ := slice_min_face hS hu'
    have htm : tmin S hS (-u θ) = -h θ := tmin_neg_dir hS (u θ)
    have hF_eq : S.filter (fun p => dot p (-u θ) = tmin S hS (-u θ)) = F θ := by
      ext p
      simp only [Finset.mem_filter, F, htm]
      have hd : dot p (-u θ) = -dot p (u θ) := by
        simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
      rw [hd, neg_inj]
    have hrot : ∀ p : ℝ × ℝ, dot p (rot90 (-u θ)) = -dot p (v θ) := fun p => by
      simp only [v, dot, rot90, Prod.fst_neg, Prod.snd_neg]; ring
    have hinf_eq : (S.filter (fun p => dot p (-u θ) = tmin S hS (-u θ))).inf' hF'
        (fun p => dot p (rot90 (-u θ))) = -b θ := by
      apply le_antisymm
      · obtain ⟨p, hpF, hp⟩ := Finset.exists_mem_eq_sup' (hF θ) (fun p => dot p (v θ))
        calc _ ≤ dot p (rot90 (-u θ)) :=
              Finset.inf'_le (f := fun p => dot p (rot90 (-u θ))) (hF_eq.symm ▸ hpF)
          _ = -b θ := by dsimp only [b]; rw [hrot, ← hp]
      · rw [Finset.le_inf'_iff]
        intro p hp
        rw [hrot]
        exact neg_le_neg (Finset.le_sup' (f := fun p => dot p (v θ)) (hF_eq ▸ hp))
    have hsup_eq : (S.filter (fun p => dot p (-u θ) = tmin S hS (-u θ))).sup' hF'
        (fun p => dot p (rot90 (-u θ))) = -a θ := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro p hp
        rw [hrot]
        exact neg_le_neg (Finset.inf'_le (f := fun p => dot p (v θ)) (hF_eq ▸ hp))
      · obtain ⟨p, hpF, hp⟩ := Finset.exists_mem_eq_inf' (hF θ) (fun p => dot p (v θ))
        calc -a θ = dot p (rot90 (-u θ)) := by dsimp only [a]; rw [hrot, ← hp]
          _ ≤ _ := Finset.le_sup' (f := fun p => dot p (rot90 (-u θ))) (hF_eq.symm ▸ hpF)
    have hba : a θ ≤ b θ := by
      obtain ⟨p, hp⟩ := hF θ
      exact (Finset.inf'_le (f := fun p => dot p (v θ)) hp).trans
        (Finset.le_sup' (f := fun p => dot p (v θ)) hp)
    rw [← sliceLen_neg_dir P (u θ) (h θ), ← htm, sliceLen, hslice, hinf_eq, hsup_eq,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hba_eq : ∀ θ, b θ - a θ = b (θ + Real.pi) - a (θ + Real.pi) := fun θ => by
    have hupi : u (θ + Real.pi) = -u θ := by
      ext <;> simp [u, Real.cos_add_pi, Real.sin_add_pi]
    have h1 := hface_len θ
    have h2 := hface_len (θ + Real.pi)
    dsimp only [h] at h1 h2
    rw [hupi] at h2
    have htm : tmin S hS (u θ) = -tmax S hS (-u θ) := by
      have := tmin_neg_dir hS (-u θ)
      simpa using this
    have h3 : sliceLen P (-u θ) (tmax S hS (-u θ)) = sliceLen P (u θ) (tmin S hS (u θ)) := by
      rw [← sliceLen_neg_dir P (-u θ) (tmax S hS (-u θ)), neg_neg, ← htm]
    have h4 : sliceLen P (u θ) (tmin S hS (u θ)) = sliceLen P (u θ) (tmax S hS (u θ)) :=
      heq_all (u θ) (hu θ)
    linarith
  let g : ℝ → ℝ := fun θ => h θ - h (θ + Real.pi)
  let d : ℝ → ℝ := fun θ => b θ - b (θ + Real.pi)
  let C : ℝ → ℝ × ℝ := fun θ => g θ • u θ + d θ • v θ
  have hrot_u : ∀ (p : ℝ × ℝ) (θ δ : ℝ),
      dot p (u (θ + δ)) = dot p (u θ) * Real.cos δ + dot p (v θ) * Real.sin δ := fun p θ δ => by
    simp only [dot, u, v, rot90, Real.cos_add, Real.sin_add]; ring
  have hrot_v : ∀ (p : ℝ × ℝ) (θ δ : ℝ),
      dot p (v (θ + δ)) = -dot p (u θ) * Real.sin δ + dot p (v θ) * Real.cos δ := fun p θ δ => by
    simp only [dot, u, v, rot90, Real.cos_add, Real.sin_add]; ring
  have hright : ∀ θ : ℝ, ∃ ε > 0, ∀ δ ∈ Ioo 0 ε,
      h (θ + δ) = h θ * Real.cos δ + b θ * Real.sin δ ∧
      b (θ + δ) = -h θ * Real.sin δ + b θ * Real.cos δ := by
    intro θ
    obtain ⟨pb, hpbF, hpb⟩ := Finset.exists_mem_eq_sup' (hF θ) (fun p => dot p (v θ))
    have hpbS : pb ∈ S := (Finset.mem_filter.mp hpbF).1
    have hpb_u : dot pb (u θ) = h θ := (Finset.mem_filter.mp hpbF).2
    have hpb_v : dot pb (v θ) = b θ := hpb.symm
    have hev : ∀ p ∈ S \ F θ, ∃ εp > 0, ∀ δ ∈ Ioo 0 εp,
        dot p (u (θ + δ)) < h θ * Real.cos δ + b θ * Real.sin δ := by
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpF := (Finset.mem_sdiff.mp hp).2
      have hlt : dot p (u θ) < h θ :=
        lt_of_le_of_ne (Finset.le_sup' (f := fun p => dot p (u θ)) hpS)
          fun heq => hpF (Finset.mem_filter.mpr ⟨hpS, heq⟩)
      have hcont : Continuous (fun δ : ℝ =>
          (h θ * Real.cos δ + b θ * Real.sin δ) - dot p (u (θ + δ))) := by
        simp_rw [hrot_u]
        fun_prop
      have hpos0 : 0 < (h θ * Real.cos 0 + b θ * Real.sin 0) - dot p (u (θ + 0)) := by
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]; linarith
      have hnhds : ∀ᶠ δ in 𝓝 (0 : ℝ),
          0 < (h θ * Real.cos δ + b θ * Real.sin δ) - dot p (u (θ + δ)) :=
        hcont.continuousAt.eventually (Ioi_mem_nhds hpos0)
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨εp, hεp, hball⟩ := hnhds
      refine ⟨εp, hεp, fun δ hδ => ?_⟩
      have := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2)
      linarith
    have hex_min : ∃ ε > 0, ε ≤ Real.pi / 2 ∧
        ∀ p ∈ S \ F θ, ∀ δ ∈ Ioo 0 ε,
          dot p (u (θ + δ)) < h θ * Real.cos δ + b θ * Real.sin δ := by
      have haux : ∀ T : Finset (ℝ × ℝ), T ⊆ S \ F θ → ∃ ε > 0, ε ≤ Real.pi / 2 ∧
          ∀ p ∈ T, ∀ δ ∈ Ioo 0 ε,
            dot p (u (θ + δ)) < h θ * Real.cos δ + b θ * Real.sin δ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact ⟨Real.pi / 2, by positivity, le_refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩
        | insert q T hq ih =>
          intro hsub
          obtain ⟨ε₁, hε₁, hle₁, hT⟩ := ih ((Finset.subset_insert q T).trans hsub)
          obtain ⟨ε₂, hε₂, hq'⟩ := hev q (hsub (Finset.mem_insert_self q T))
          refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hle₁, fun p hp δ hδ => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hpT
          · exact hq' δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
          · exact hT p hpT δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
      exact haux (S \ F θ) (Subset.refl _)
    obtain ⟨ε, hε, hεpi, hoff⟩ := hex_min
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    have hsin : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ.1 (lt_of_lt_of_le hδ.2 (hεpi.trans (by linarith [Real.pi_pos])))
    have hh_eq : h (θ + δ) = h θ * Real.cos δ + b θ * Real.sin δ := by
      apply le_antisymm
      · conv_lhs => dsimp only [h, tmax]
        rw [Finset.sup'_le_iff]
        intro p hpS
        by_cases hpF : p ∈ F θ
        · rw [hrot_u, (Finset.mem_filter.mp hpF).2]
          have hle : dot p (v θ) ≤ b θ := Finset.le_sup' (f := fun p => dot p (v θ)) hpF
          nlinarith
        · exact (hoff p (Finset.mem_sdiff.mpr ⟨hpS, hpF⟩) δ hδ).le
      · calc h θ * Real.cos δ + b θ * Real.sin δ = dot pb (u (θ + δ)) := by
              rw [hrot_u, hpb_u, hpb_v]
          _ ≤ h (θ + δ) := Finset.le_sup' (f := fun p => dot p (u (θ + δ))) hpbS
    refine ⟨hh_eq, ?_⟩
    apply le_antisymm
    · dsimp only [b]
      rw [Finset.sup'_le_iff]
      intro p hpF'
      have hpS := (Finset.mem_filter.mp hpF').1
      have hpu' : dot p (u (θ + δ)) = h θ * Real.cos δ + b θ * Real.sin δ := by
        rw [(Finset.mem_filter.mp hpF').2, hh_eq]
      have hpF : p ∈ F θ := by
        by_contra hnot
        exact absurd hpu' (ne_of_lt (hoff p (Finset.mem_sdiff.mpr ⟨hpS, hnot⟩) δ hδ))
      have hpu : dot p (u θ) = h θ := (Finset.mem_filter.mp hpF).2
      have hpv : dot p (v θ) = b θ := by
        rw [hrot_u, hpu] at hpu'
        have : (dot p (v θ) - b θ) * Real.sin δ = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hsin.ne']
      rw [hrot_v, hpu, hpv]
    · have hpbF' : pb ∈ F (θ + δ) :=
        Finset.mem_filter.mpr ⟨hpbS, by rw [hrot_u, hpb_u, hpb_v, hh_eq]⟩
      calc -h θ * Real.sin δ + b θ * Real.cos δ = dot pb (v (θ + δ)) := by
            rw [hrot_v, hpb_u, hpb_v]
        _ ≤ b (θ + δ) := Finset.le_sup' (f := fun p => dot p (v (θ + δ))) hpbF'
  have hleft : ∀ θ : ℝ, ∃ ε > 0, ∀ δ ∈ Ioo (-ε) 0,
      h (θ + δ) = h θ * Real.cos δ + a θ * Real.sin δ ∧
      b (θ + δ) = -h θ * Real.sin δ + a θ * Real.cos δ := by
    intro θ
    obtain ⟨pa, hpaF, hpa⟩ := Finset.exists_mem_eq_inf' (hF θ) (fun p => dot p (v θ))
    have hpaS : pa ∈ S := (Finset.mem_filter.mp hpaF).1
    have hpa_u : dot pa (u θ) = h θ := (Finset.mem_filter.mp hpaF).2
    have hpa_v : dot pa (v θ) = a θ := hpa.symm
    have hev : ∀ p ∈ S \ F θ, ∃ εp > 0, ∀ δ ∈ Ioo (-εp) 0,
        dot p (u (θ + δ)) < h θ * Real.cos δ + a θ * Real.sin δ := by
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpF := (Finset.mem_sdiff.mp hp).2
      have hlt : dot p (u θ) < h θ :=
        lt_of_le_of_ne (Finset.le_sup' (f := fun p => dot p (u θ)) hpS)
          fun heq => hpF (Finset.mem_filter.mpr ⟨hpS, heq⟩)
      have hcont : Continuous (fun δ : ℝ =>
          (h θ * Real.cos δ + a θ * Real.sin δ) - dot p (u (θ + δ))) := by
        simp_rw [hrot_u]
        fun_prop
      have hpos0 : 0 < (h θ * Real.cos 0 + a θ * Real.sin 0) - dot p (u (θ + 0)) := by
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]; linarith
      have hnhds : ∀ᶠ δ in 𝓝 (0 : ℝ),
          0 < (h θ * Real.cos δ + a θ * Real.sin δ) - dot p (u (θ + δ)) :=
        hcont.continuousAt.eventually (Ioi_mem_nhds hpos0)
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨εp, hεp, hball⟩ := hnhds
      refine ⟨εp, hεp, fun δ hδ => ?_⟩
      have := hball (by rw [Real.dist_eq, sub_zero, abs_of_neg hδ.2]; linarith [hδ.1])
      linarith
    have hex_min : ∃ ε > 0, ε ≤ Real.pi / 2 ∧
        ∀ p ∈ S \ F θ, ∀ δ ∈ Ioo (-ε) 0,
          dot p (u (θ + δ)) < h θ * Real.cos δ + a θ * Real.sin δ := by
      have haux : ∀ T : Finset (ℝ × ℝ), T ⊆ S \ F θ → ∃ ε > 0, ε ≤ Real.pi / 2 ∧
          ∀ p ∈ T, ∀ δ ∈ Ioo (-ε) 0,
            dot p (u (θ + δ)) < h θ * Real.cos δ + a θ * Real.sin δ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact ⟨Real.pi / 2, by positivity, le_refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩
        | insert q T hq ih =>
          intro hsub
          obtain ⟨ε₁, hε₁, hle₁, hT⟩ := ih ((Finset.subset_insert q T).trans hsub)
          obtain ⟨ε₂, hε₂, hq'⟩ := hev q (hsub (Finset.mem_insert_self q T))
          refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hle₁, fun p hp δ hδ => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hpT
          · exact hq' δ ⟨by linarith [min_le_right ε₁ ε₂, hδ.1], hδ.2⟩
          · exact hT p hpT δ ⟨by linarith [min_le_left ε₁ ε₂, hδ.1], hδ.2⟩
      exact haux (S \ F θ) (Subset.refl _)
    obtain ⟨ε, hε, hεpi, hoff⟩ := hex_min
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    have hsin : Real.sin δ < 0 := by
      have hpos : 0 < Real.sin (-δ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hδ.2])
          (by linarith [hδ.1, hεpi, Real.pi_pos])
      rw [Real.sin_neg] at hpos
      linarith
    have hh_eq : h (θ + δ) = h θ * Real.cos δ + a θ * Real.sin δ := by
      apply le_antisymm
      · conv_lhs => dsimp only [h, tmax]
        rw [Finset.sup'_le_iff]
        intro p hpS
        by_cases hpF : p ∈ F θ
        · rw [hrot_u, (Finset.mem_filter.mp hpF).2]
          have hge : a θ ≤ dot p (v θ) := Finset.inf'_le (f := fun p => dot p (v θ)) hpF
          nlinarith
        · exact (hoff p (Finset.mem_sdiff.mpr ⟨hpS, hpF⟩) δ hδ).le
      · calc h θ * Real.cos δ + a θ * Real.sin δ = dot pa (u (θ + δ)) := by
              rw [hrot_u, hpa_u, hpa_v]
          _ ≤ h (θ + δ) := Finset.le_sup' (f := fun p => dot p (u (θ + δ))) hpaS
    refine ⟨hh_eq, ?_⟩
    apply le_antisymm
    · dsimp only [b]
      rw [Finset.sup'_le_iff]
      intro p hpF'
      have hpS := (Finset.mem_filter.mp hpF').1
      have hpu' : dot p (u (θ + δ)) = h θ * Real.cos δ + a θ * Real.sin δ := by
        rw [(Finset.mem_filter.mp hpF').2, hh_eq]
      have hpF : p ∈ F θ := by
        by_contra hnot
        exact absurd hpu' (ne_of_lt (hoff p (Finset.mem_sdiff.mpr ⟨hpS, hnot⟩) δ hδ))
      have hpu : dot p (u θ) = h θ := (Finset.mem_filter.mp hpF).2
      have hpv : dot p (v θ) = a θ := by
        rw [hrot_u, hpu] at hpu'
        have : (dot p (v θ) - a θ) * Real.sin δ = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hsin.ne]
      rw [hrot_v, hpu, hpv]
    · have hpaF' : pa ∈ F (θ + δ) :=
        Finset.mem_filter.mpr ⟨hpaS, by rw [hrot_u, hpa_u, hpa_v, hh_eq]⟩
      calc -h θ * Real.sin δ + a θ * Real.cos δ = dot pa (v (θ + δ)) := by
            rw [hrot_v, hpa_u, hpa_v]
        _ ≤ b (θ + δ) := Finset.le_sup' (f := fun p => dot p (v (θ + δ))) hpaF'
  have hC_loc : IsLocallyConstant C := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    obtain ⟨ε₁, hε₁, hr₁⟩ := hright θ
    obtain ⟨ε₂, hε₂, hr₂⟩ := hright (θ + Real.pi)
    obtain ⟨ε₃, hε₃, hl₁⟩ := hleft θ
    obtain ⟨ε₄, hε₄, hl₂⟩ := hleft (θ + Real.pi)
    let ε : ℝ := min (min ε₁ ε₂) (min ε₃ ε₄)
    have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun θ' hθ' => ?_⟩
    rw [Real.dist_eq] at hθ'
    let δ : ℝ := θ' - θ
    have hθ'_eq : θ' = θ + δ := by simp only [δ]; ring
    rw [hθ'_eq]
    have hC_step : ∀ (hg' : g (θ + δ) = g θ * Real.cos δ + d θ * Real.sin δ)
        (hd' : d (θ + δ) = -g θ * Real.sin δ + d θ * Real.cos δ),
        C (θ + δ) = C θ := fun hg' hd' => by
      ext
      · simp only [C, u, v, rot90, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hg', hd',
          Real.cos_add, Real.sin_add]
        have hcs := Real.cos_sq_add_sin_sq δ
        linear_combination (g θ * Real.cos θ - d θ * Real.sin θ) * hcs
      · simp only [C, u, v, rot90, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hg', hd',
          Real.cos_add, Real.sin_add]
        have hcs := Real.cos_sq_add_sin_sq δ
        linear_combination (g θ * Real.sin θ + d θ * Real.cos θ) * hcs
    rcases lt_trichotomy δ 0 with hneg | hzero | hpos
    · have hδ3 : δ ∈ Ioo (-ε₃) 0 :=
        ⟨by linarith [(abs_lt.mp hθ').1, (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left _ _)], hneg⟩
      have hδ4 : δ ∈ Ioo (-ε₄) 0 :=
        ⟨by linarith [(abs_lt.mp hθ').1, (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right _ _)], hneg⟩
      have h1 := hl₁ δ hδ3
      have h2 := hl₂ δ hδ4
      rw [show θ + Real.pi + δ = θ + δ + Real.pi by ring] at h2
      have ha_eq : a θ - a (θ + Real.pi) = d θ := by
        dsimp only [d]; linarith [hba_eq θ]
      exact hC_step (by dsimp only [g]; rw [h1.1, h2.1]; linear_combination ha_eq * Real.sin δ)
        (by dsimp only [d, g] at ha_eq ⊢; rw [h1.2, h2.2]; linear_combination ha_eq * Real.cos δ)
    · rw [hzero, add_zero]
    · have hδ1 : δ ∈ Ioo 0 ε₁ :=
        ⟨hpos, lt_of_lt_of_le (abs_lt.mp hθ').2 ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hδ2 : δ ∈ Ioo 0 ε₂ :=
        ⟨hpos, lt_of_lt_of_le (abs_lt.mp hθ').2 ((min_le_left _ _).trans (min_le_right _ _))⟩
      have h1 := hr₁ δ hδ1
      have h2 := hr₂ δ hδ2
      rw [show θ + Real.pi + δ = θ + δ + Real.pi by ring] at h2
      exact hC_step (by dsimp only [g, d]; rw [h1.1, h2.1]; ring)
        (by dsimp only [g, d]; rw [h1.2, h2.2]; ring)
  let c : ℝ × ℝ := (1 / 2 : ℝ) • C 0
  have hg_eq : ∀ θ : ℝ, h θ - h (θ + Real.pi) = 2 * dot c (u θ) := fun θ => by
    have hCeq : C θ = C 0 := by
      have := hC_loc.eq_const 0
      exact congrFun this θ
    have hdot : dot (C θ) (u θ) = g θ := by
      simp only [C, dot, u, v, rot90, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination g θ * hcs
    rw [hCeq] at hdot
    dsimp only [c, g] at hdot ⊢
    rw [dot_smul]
    linarith
  refine ⟨c, fun x hx => ?_⟩
  by_contra hy
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_closed : IsClosed P := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, α, hfy, hfP⟩ := geometric_hahn_banach_point_closed hP_conv hP_closed hy
  let w₁ : ℝ := -f (1, 0)
  let w₂ : ℝ := -f (0, 1)
  have hf_eq : ∀ p : ℝ × ℝ, -f p = dot p (w₁, w₂) := fun p => by
    have hp_decomp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp_decomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [dot, w₁, w₂]
    ring
  have hsep : ∀ b ∈ P, dot b (w₁, w₂) < dot ((2 : ℝ) • c - x) (w₁, w₂) := fun b hb => by
    rw [← hf_eq b, ← hf_eq ((2 : ℝ) • c - x)]
    linarith [hfy, hfP b hb]
  have hw_ne : (w₁, w₂) ≠ (0, 0) := by
    intro h0
    have h := hsep x hx
    rw [h0] at h
    simp only [dot, mul_zero, add_zero, lt_self_iff_false] at h
  let z : ℂ := ⟨w₁, w₂⟩
  have hz : z ≠ 0 := by
    intro h0
    apply hw_ne
    exact Prod.ext (by simpa [z] using congrArg Complex.re h0)
      (by simpa [z] using congrArg Complex.im h0)
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let θ : ℝ := z.arg
  have hw1 : w₁ = ‖z‖ * Real.cos θ := by
    have hcos : Real.cos θ = w₁ / ‖z‖ := Complex.cos_arg hz
    rw [hcos, mul_div_cancel₀ _ hznorm.ne']
  have hw2 : w₂ = ‖z‖ * Real.sin θ := by
    have hsin : Real.sin θ = w₂ / ‖z‖ := Complex.sin_arg z
    rw [hsin, mul_div_cancel₀ _ hznorm.ne']
  have hdot_w : ∀ p : ℝ × ℝ, dot p (w₁, w₂) = ‖z‖ * dot p (u θ) := fun p => by
    simp only [dot, u, hw1, hw2]; ring
  obtain ⟨p_max, hp_maxS, hp_max⟩ := Finset.exists_mem_eq_sup' hS (fun p => dot p (u θ))
  have hlt_max : h θ < dot ((2 : ℝ) • c - x) (u θ) := by
    have h1 := hsep p_max (subset_convexHull ℝ _ hp_maxS)
    rw [hdot_w, hdot_w, ← hp_max] at h1
    exact (mul_lt_mul_iff_right₀ hznorm).mp h1
  have hx_le : dot x (-u θ) ≤ h (θ + Real.pi) := by
    have hupi : u (θ + Real.pi) = -u θ := by
      ext <;> simp [u, Real.cos_add_pi, Real.sin_add_pi]
    dsimp only [h]
    rw [hupi]
    exact (dot_mem_Icc hS (-u θ) hx).2
  have hy_dot : dot ((2 : ℝ) • c - x) (u θ) = 2 * dot c (u θ) + dot x (-u θ) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
      Prod.snd_neg, smul_eq_mul]
    ring
  linarith [hg_eq θ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381781.main) := by
  classical
  rintro ⟨P, hP_conv, hP_int, hP_not, n, Q, hQ_zono, hQ_union, hQ_disj⟩
  have hS_ex : ∀ i : Fin n, ∃ S : Finset (ℝ × ℝ),
      Q i = convexHull ℝ (S : Set (ℝ × ℝ)) ∧ (interior (Q i)).Nonempty :=
    fun i => (hQ_zono i).1
  choose SQ hSQ hQ_int using hS_ex
  have hSQ_ne : ∀ i : Fin n, (SQ i).Nonempty := fun i => by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hx⟩ := hQ_int i
    have hxQ : x ∈ Q i := interior_subset hx
    rw [hSQ i, hemp, Finset.coe_empty, convexHull_empty] at hxQ
    exact hxQ
  let SP : Finset (ℝ × ℝ) := Finset.univ.biUnion SQ
  have hSP_eq : P = convexHull ℝ (SP : Set (ℝ × ℝ)) := by
    apply le_antisymm
    · rw [← hQ_union]
      intro x hx
      rw [mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      rw [hSQ i] at hi
      exact convexHull_mono (by
        intro y hy
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩)) hi
    · refine convexHull_min ?_ hP_conv
      intro y hy
      rw [Finset.mem_coe, Finset.mem_biUnion] at hy
      obtain ⟨i, _, hyi⟩ := hy
      rw [← hQ_union]
      exact mem_iUnion.mpr ⟨i, hSQ i ▸ subset_convexHull ℝ _ hyi⟩
  have hSP_ne : SP.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hx⟩ := hP_int
    have hxP : x ∈ P := interior_subset hx
    rw [hSP_eq, hemp, Finset.coe_empty, convexHull_empty] at hxP
    exact hxP
  have hP_poly : IsConvexPolygon P := ⟨SP, hSP_eq, hP_int⟩
  have hP_symm : IsCentrallySymmetric P := by
    rw [hSP_eq]
    refine centrallySymmetric_of_endpoints_eq hSP_ne fun u hu => ?_
    let E : Finset ℝ :=
      Finset.univ.biUnion fun i => {tmin (SQ i) (hSQ_ne i) u, tmax (SQ i) (hSQ_ne i) u}
    let B : Finset ℝ := {tmin SP hSP_ne u, tmax SP hSP_ne u} ∪ E
    have hadd : ∀ t : ℝ, t ∉ (E : Set ℝ) →
        sliceLen P u t = ∑ i : Fin n, sliceLen (Q i) u t := by
      intro t htE
      have hvol_i : ∀ i : Fin n,
          volume (slice (interior (Q i)) u t) = volume (slice (Q i) u t) := fun i => by
        have hnot_min : t ≠ tmin (SQ i) (hSQ_ne i) u := fun h =>
          htE (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, by simp [h]⟩))
        have hnot_max : t ≠ tmax (SQ i) (hSQ_ne i) u := fun h =>
          htE (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, by simp [h]⟩))
        by_cases hmem : t ∈ Ioo (tmin (SQ i) (hSQ_ne i) u) (tmax (SQ i) (hSQ_ne i) u)
        · rw [hSQ i]
          set A := slice (convexHull ℝ (SQ i : Set (ℝ × ℝ))) u t
          have h1 : Ioo (sInf A) (sSup A) ⊆ slice (interior (convexHull ℝ (SQ i : Set (ℝ × ℝ)))) u t :=
            slice_interior_contains_Ioo (hSQ_ne i) hu hmem
          have h2 : slice (interior (convexHull ℝ (SQ i : Set (ℝ × ℝ)))) u t ⊆ A :=
            fun s hs => show pt u t s ∈ _ from interior_subset (show pt u t s ∈ interior _ from hs)
          have h3 : A = Icc (sInf A) (sSup A) :=
            slice_eq_Icc (hSQ_ne i) hu ⟨hmem.1.le, hmem.2.le⟩
          apply le_antisymm (measure_mono h2)
          calc volume A = volume (Icc (sInf A) (sSup A)) := by conv_lhs => rw [h3]
            _ = volume (Ioo (sInf A) (sSup A)) := by rw [Real.volume_Icc, Real.volume_Ioo]
            _ ≤ volume (slice (interior (convexHull ℝ (SQ i : Set (ℝ × ℝ)))) u t) :=
                measure_mono h1
        · have hout : t < tmin (SQ i) (hSQ_ne i) u ∨ tmax (SQ i) (hSQ_ne i) u < t := by
            rcases lt_or_gt_of_ne hnot_min with hlt | hgt
            · exact Or.inl hlt
            · rcases lt_or_gt_of_ne hnot_max with hlt2 | hgt2
              · exact absurd ⟨hgt, hlt2⟩ hmem
              · exact Or.inr hgt2
          have hemp : slice (Q i) u t = ∅ := by
            rw [hSQ i]; exact slice_empty_of_not_mem (hSQ_ne i) hu hout
          have hemp_int : slice (interior (Q i)) u t = ∅ :=
            eq_empty_of_subset_empty
              (hemp ▸ fun s hs => show pt u t s ∈ Q i from
                interior_subset (show pt u t s ∈ interior (Q i) from hs))
          rw [hemp, hemp_int]
      have hdisj_s :
          Pairwise (Function.onFun Disjoint fun i : Fin n => slice (interior (Q i)) u t) :=
        fun i j hij => Set.disjoint_left.mpr fun s hi hj =>
          Set.disjoint_left.mp (hQ_disj hij)
            (show pt u t s ∈ interior (Q i) from hi)
            (show pt u t s ∈ interior (Q j) from hj)
      have hmeas_s : ∀ i : Fin n, MeasurableSet (slice (interior (Q i)) u t) := fun i => by
        have hcont : Continuous (fun s : ℝ => pt u t s) :=
          (continuous_const.sub (continuous_id.mul continuous_const)).prodMk
            (continuous_const.add (continuous_id.mul continuous_const))
        exact (isOpen_interior.preimage hcont).measurableSet
      have hvol_eq : volume (slice P u t) = ∑ i : Fin n, volume (slice (Q i) u t) := by
        apply le_antisymm
        · have hsub : slice P u t ⊆ ⋃ i : Fin n, slice (Q i) u t := by
            intro s hs
            change pt u t s ∈ P at hs
            rw [← hQ_union, mem_iUnion] at hs
            obtain ⟨i, hi⟩ := hs
            exact mem_iUnion.mpr ⟨i, hi⟩
          calc volume (slice P u t)
              ≤ volume (⋃ i : Fin n, slice (Q i) u t) := measure_mono hsub
            _ ≤ ∑' i : Fin n, volume (slice (Q i) u t) := measure_iUnion_le _
            _ = ∑ i : Fin n, volume (slice (Q i) u t) := tsum_fintype _
        · have hsub : (⋃ i : Fin n, slice (interior (Q i)) u t) ⊆ slice P u t := by
            intro s hs
            rw [mem_iUnion] at hs
            obtain ⟨i, hi⟩ := hs
            change pt u t s ∈ P
            rw [← hQ_union]
            exact mem_iUnion.mpr ⟨i, interior_subset hi⟩
          calc ∑ i : Fin n, volume (slice (Q i) u t)
              = ∑ i : Fin n, volume (slice (interior (Q i)) u t) := by
                  simp_rw [← hvol_i]
            _ = ∑' i : Fin n, volume (slice (interior (Q i)) u t) := (tsum_fintype _).symm
            _ = volume (⋃ i : Fin n, slice (interior (Q i)) u t) :=
                  (measure_iUnion hdisj_s hmeas_s).symm
            _ ≤ volume (slice P u t) := measure_mono hsub
      have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)), volume (slice (Q i) u t) ≠ ⊤ :=
        fun i _ => by
          rw [hSQ i]
          exact (slice_isCompact (hSQ_ne i) hu t).measure_lt_top.ne
      simp only [sliceLen, hvol_eq, ENNReal.toReal_sum hfin]
    have hr_eq : ∀ t : ℝ, rLim SP hSP_ne u t = ∑ i : Fin n, rLim (SQ i) (hSQ_ne i) u t := fun t => by
      have h1 : Tendsto (sliceLen P u) (𝓝[>] t) (𝓝 (rLim SP hSP_ne u t)) := by
        rw [hSP_eq]; exact tendsto_rLim hSP_ne (hSP_eq ▸ hP_int) hu t
      have h2 : Tendsto (fun x => ∑ i : Fin n, sliceLen (Q i) u x) (𝓝[>] t)
          (𝓝 (∑ i : Fin n, rLim (SQ i) (hSQ_ne i) u t)) :=
        tendsto_finsetSum Finset.univ fun i _ => by
          rw [hSQ i]; exact tendsto_rLim (hSQ_ne i) (hSQ i ▸ hQ_int i) hu t
      have h1' : Tendsto (fun x => ∑ i : Fin n, sliceLen (Q i) u x) (𝓝[>] t)
          (𝓝 (rLim SP hSP_ne u t)) :=
        h1.congr' ((eventually_notMem_finset_nhdsGT E t).mono fun x hx => hadd x hx)
      exact tendsto_nhds_unique h1' h2
    have hl_eq : ∀ t : ℝ, lLim SP hSP_ne u t = ∑ i : Fin n, lLim (SQ i) (hSQ_ne i) u t := fun t => by
      have h1 : Tendsto (sliceLen P u) (𝓝[<] t) (𝓝 (lLim SP hSP_ne u t)) := by
        rw [hSP_eq]; exact tendsto_lLim hSP_ne (hSP_eq ▸ hP_int) hu t
      have h2 : Tendsto (fun x => ∑ i : Fin n, sliceLen (Q i) u x) (𝓝[<] t)
          (𝓝 (∑ i : Fin n, lLim (SQ i) (hSQ_ne i) u t)) :=
        tendsto_finsetSum Finset.univ fun i _ => by
          rw [hSQ i]; exact tendsto_lLim (hSQ_ne i) (hSQ i ▸ hQ_int i) hu t
      have h1' : Tendsto (fun x => ∑ i : Fin n, sliceLen (Q i) u x) (𝓝[<] t)
          (𝓝 (lLim SP hSP_ne u t)) :=
        h1.congr' ((eventually_notMem_finset_nhdsLT E t).mono fun x hx => hadd x hx)
      exact tendsto_nhds_unique h1' h2
    have hP_jump := sum_jump_eq hSP_ne (hSP_eq ▸ hP_int) hu
      (Finset.mem_union_left E (by simp) : tmin SP hSP_ne u ∈ B)
      (Finset.mem_union_left E (by simp) : tmax SP hSP_ne u ∈ B)
    have hQ_jump : ∀ i : Fin n,
        ∑ t ∈ B, (rLim (SQ i) (hSQ_ne i) u t - lLim (SQ i) (hSQ_ne i) u t) = 0 := fun i => by
      have hmin_i : tmin (SQ i) (hSQ_ne i) u ∈ B :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)
      have hmax_i : tmax (SQ i) (hSQ_ne i) u ∈ B :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)
      rw [sum_jump_eq (hSQ_ne i) (hSQ i ▸ hQ_int i) hu hmin_i hmax_i,
        sliceLen_endpoints_eq_of_symm (hSQ_ne i) (hSQ i ▸ (hQ_zono i).2) hu, sub_self]
    have hsum_zero : ∑ t ∈ B, (rLim SP hSP_ne u t - lLim SP hSP_ne u t) = 0 := by
      calc ∑ t ∈ B, (rLim SP hSP_ne u t - lLim SP hSP_ne u t)
          = ∑ t ∈ B, ∑ i : Fin n, (rLim (SQ i) (hSQ_ne i) u t - lLim (SQ i) (hSQ_ne i) u t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hr_eq t, hl_eq t, ← Finset.sum_sub_distrib]
        _ = ∑ i : Fin n, ∑ t ∈ B, (rLim (SQ i) (hSQ_ne i) u t - lLim (SQ i) (hSQ_ne i) u t) :=
            Finset.sum_comm
        _ = 0 := by simp [hQ_jump]
    linarith
  exact hP_not ⟨hP_poly, hP_symm⟩

end
