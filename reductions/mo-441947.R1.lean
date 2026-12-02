import OMAStatements.S_mo_441947
import Mathlib

/-!
# Triangles in real-rooted polynomial lobes

For scale A > 1, affine normalization embeds every proposed-family ratio in the
set of general polynomial ratios. If 1 < M ≤ A, keep the same triangle and
exponent. Its height stays admissible while the lobe area increases by a factor
of at most A/M, by the substitution y = Mx/A. Taking M = ⌊A⌋ proves that a
limit at integer scales suffices. The symmetric quartic at A = √2 supplies
an explicit ratio 5/6.

The remaining hypotheses separate the asymptotic optimization of the explicit
family from dominance over arbitrary real-rooted lobes. Earlier work on the
strict global upper bound appears in the statement PR by @strickvl
(https://github.com/lefttosolve2/open-math-agents/pull/129176).
-/

namespace OMA.R_mo_441947_R1

open OMA.S_mo_441947 Set Filter Polynomial
open scoped Interval Topology Polynomial

private lemma shoulder_le_of_chords {F : ℝ → ℝ} {w s : ℝ}
    (hs : 0 ≤ s) (hF : 0 ≤ F s)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ F ((1-t)*w)) :
    shoulder w s ≤ F s := by
  unfold shoulder
  split_ifs with hw
  · apply max_le hF
    by_cases hsw : s ≤ w
    · have h := hline (1-s/w) ⟨by linarith [(div_le_one hw).2 hsw],
          by linarith [div_nonneg hs hw.le]⟩
      rwa [show (1-(1-s/w))*w = s by field_simp; ring] at h
    · linarith [(one_le_div₀ hw).2 (le_of_not_ge hsw)]
  · exact hF

private lemma embed {A : ℝ} (hA : 1 < A) : familyRatios A ⊆ ratios := by
  rintro r ⟨n,l,u,a,h,_,hl,hlu,hu,ha,hh,hleft,hright,rfl⟩
  let D := (u-l)/2
  let c := (u+l)/2
  let g := fun x : ℝ => D*x+c
  let inv := fun y : ℝ => (y-c)/D
  have hd : 0 < D := by dsimp [D]; linarith
  have hg (y : ℝ) : g (inv y) = y := by dsimp [g,inv]; field_simp; ring
  have hgm : StrictMono g := fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy hd) _
  have gl : g (-1) = l := by dsimp [g,D,c]; ring
  have gu : g 1 = u := by dsimp [g,D,c]; ring
  let z : ℝ[X] := C D * X + C c
  let v : ℝ[X] := C A⁻¹ * z
  let p : ℝ[X] := C h⁻¹ * ((1-z)*(1+z)) * ((1-v)*(1+v))^n
  have hz : z.natDegree ≤ 1 := by dsimp [z]; compute_degree
  have hv : v.natDegree ≤ 1 := by
    dsimp [v]; exact (natDegree_C_mul_le ..).trans hz
  have splitFactors (q : ℝ[X]) (hq : q.natDegree ≤ 1) : ((1-q)*(1+q)).Splits := by
    apply Splits.mul <;> apply Splits.of_natDegree_le_one
    · exact (natDegree_sub_le ..).trans (max_le (by simp) hq)
    · exact (natDegree_add_le ..).trans (max_le (by simp) hq)
  have hp : p.Splits := ((Splits.C _).mul (splitFactors z hz)).mul ((splitFactors v hv).pow _)
  have he (x : ℝ) : p.eval x = family A n (g x) / h := by
    simp [p,z,v,g,family,div_eq_mul_inv]; ring
  have fn {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ family A n x := by
    have h₁ : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
    have hs : (x/A)^2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; nlinarith
    exact mul_nonneg h₁ (pow_nonneg (by linarith) _)
  have fp {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < family A n x := by
    have h₁ : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
    have hs : (x/A)^2 < 1 := by rw [div_pow, div_lt_one (by positivity)]; nlinarith
    exact mul_pos h₁ (pow_pos (by linarith) _)
  refine ⟨p, inv a, inv (-1), inv 1, hp, ⟨hgm.le_iff_le.mp ?_,hgm.le_iff_le.mp ?_⟩,
    hgm.le_iff_le.mp ?_, hgm.le_iff_le.mp ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gl,hg] using ha.1
  · simpa [gu,hg] using ha.2
  · simpa [hg,gl] using hl
  · simpa [hg,gu] using hu
  · simp [he,hg,family]
  · simp [he,hg,family]
  · intro x hx
    rw [he]; exact div_pos (fp ⟨by simpa [hg] using hgm hx.1, by simpa [hg] using hgm hx.2⟩) hh
  · rw [he,hg,le_div_iff₀ hh]; simpa using hleft 1 (by constructor <;> norm_num)
  · intro s hs
    apply shoulder_le_of_chords (F := fun t => p.eval (inv a - t)) hs.1
    · rw [he]; apply div_nonneg _ hh.le; apply fn; constructor
      · rw [← hg (-1)]; exact hgm.monotone (by linarith [hs.2])
      · calc g (inv a - s) ≤ g (inv a) := hgm.monotone (by linarith [hs.1])
             _ ≤ 1 := by rw [hg]; linarith [ha.2]
    · intro t ht
      rw [he,le_div_iff₀ hh]
      apply (hleft t ht).trans_eq
      congr 1
      dsimp [g] at gl ⊢
      have ha' := hg a
      dsimp [g] at ha'
      linear_combination (1-t)*(-gl) + t*(-ha')
  · intro s hs
    apply shoulder_le_of_chords (F := fun t => p.eval (inv a + t)) hs.1
    · rw [he]; apply div_nonneg _ hh.le; apply fn; constructor
      · calc -1 ≤ g (inv a) := by rw [hg]; linarith [ha.1]
             _ ≤ g (inv a + s) := hgm.monotone (by linarith [hs.1])
      · rw [← hg 1]; exact hgm.monotone (by linarith [hs.2])
    · intro t ht
      rw [he,le_div_iff₀ hh]
      apply (hright t ht).trans_eq
      congr 1
      dsimp [g] at gu ⊢
      have ha' := hg a
      dsimp [g] at ha'
      linear_combination (1-t)*(-gu) + t*(-ha')
  · simp_rw [he]
    rw [intervalIntegral.integral_div]
    have hi := intervalIntegral.integral_comp_mul_add (family A n) (a := inv (-1)) (b := inv 1) hd.ne' c
    change (∫ x in inv (-1)..inv 1, family A n (g x)) = D⁻¹ * ∫ x in g (inv (-1))..g (inv 1), family A n x at hi
    rw [hg,hg] at hi
    rw [hi]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]; dsimp [D]; ring

/-- The symmetric quartic admits the full-width tent of height one.
At A = √2 its integral is 6/5. -/
private lemma quartic : (5/6 : ℝ) ∈ familyRatios (Real.sqrt 2) := by
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have ev (x : ℝ) : family (Real.sqrt 2) 1 x = (1-x^2)*(1-x^2/2) := by
    simp [family,div_pow,sq]
  have line {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      1-x ≤ (1-x^2)*(1-x^2/2) := by
    have e : 0 ≤ 2-x*(1+x) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 2+x by linarith [hx.1])]
    nlinarith [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) e]
  refine ⟨1,-1,1,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by constructor <;> norm_num,by norm_num,?_,?_,?_⟩
  · intro t ht
    rw [ev]
    convert line (x := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ using 1 <;> ring
  · intro t ht
    rw [ev]
    convert line (x := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ using 1 <;> ring
  · have poly (x : ℝ) : family (Real.sqrt 2) 1 x = (1 - (3/2)*x^2) + (1/2)*x^4 := by rw [ev]; ring
    simp_rw [poly]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · norm_num [intervalIntegral.integral_const, integral_pow]
    all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma fam_nonneg {A x : ℝ} (hA : 1 < A) (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    0 ≤ family A n x := by
  have h : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  have h' : (x/A)^2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; nlinarith
  exact mul_nonneg h (pow_nonneg (by linarith) _)

private lemma scale_transfer {M A r : ℝ} (hM : 1 < M) (hMA : M ≤ A)
    (hr : r ∈ familyRatios M) : ∃ s ∈ familyRatios A, M/A*r ≤ s := by
  obtain ⟨n,l,u,a,h,hn,hl,hlu,hu,ha,hh,htl,htr,rfl⟩ := hr
  have hA := hM.trans_le hMA
  let k := M/A
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k ≤ 1 := (div_le_one (by linarith : 0 < A)).mpr hMA
  have hsq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : x^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  have nonneg_base {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
      0 ≤ 1-(x/M)^2 := by
    rw [div_pow]; have := (div_le_one (show 0 < M^2 by positivity)).mpr (show x^2 ≤ M^2 by nlinarith [hsq hx]); linarith
  have mono {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : family M n x ≤ family A n x := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hsq hx))
    apply pow_le_pow_left₀ (nonneg_base hx)
    simp only [div_pow, sub_le_sub_iff_left]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have stretch {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : family A n x ≤ family M n (k*x) := by
    have eq : k*x/M = x/A := by dsimp [k]; field_simp
    unfold family
    rw [eq]
    apply mul_le_mul_of_nonneg_right
    · rw [mul_pow]; nlinarith [mul_nonneg (show 0 ≤ 1-k^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ 1+k by linarith)]) (sq_nonneg x)]
    · apply pow_nonneg; rw [div_pow]
      have := (div_le_one (show 0 < A^2 by positivity)).mpr (show x^2 ≤ A^2 by nlinarith [hsq hx])
      linarith
  have cont (B : ℝ) : Continuous (family B n) := by unfold family; fun_prop
  have ipos (B : ℝ) (hb : 1 < B) : 0 < ∫ x in (-1 : ℝ)..1, family B n x := by
    apply intervalIntegral.integral_pos (by norm_num) (cont B).continuousOn
    · intro x hx; exact fam_nonneg hb ⟨hx.1.le,hx.2⟩ n
    · exact ⟨0,by constructor <;> norm_num,by simp [family]⟩
  have icomp : k*(∫ x in (-1 : ℝ)..1, family A n x) ≤ ∫ x in (-1 : ℝ)..1, family M n x := by
    calc
      _ ≤ k*(∫ x in (-1 : ℝ)..1, family M n (k*x)) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        exact intervalIntegral.integral_mono_on (by norm_num) ((cont A).intervalIntegrable ..)
          (((cont M).comp (continuous_const.mul continuous_id)).intervalIntegrable ..) (fun x hx => stretch hx)
      _ = ∫ x in -k..k, family M n x := by
        simp [intervalIntegral.integral_comp_mul_left _ hk.ne', hk.ne']
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) hk1 _ ((cont M).intervalIntegrable ..)
        apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        exact MeasureTheory.ae_of_all _ (fun x hx => fam_nonneg hM ⟨hx.1.le,hx.2⟩ n)
  have chord {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      (1-t)*b+t*a ∈ Icc (-1 : ℝ) 1 := by
    have ha' : a ∈ Icc (-1 : ℝ) 1 := ⟨hl.trans ha.1,ha.2.trans hu⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1+b by linarith [hb.1]),
        mul_nonneg ht.1 (show 0 ≤ 1+a by linarith [ha'.1])]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb.2),mul_nonneg ht.1 (sub_nonneg.mpr ha'.2)]
  refine ⟨_,⟨n,l,u,a,h,hn,hl,hlu,hu,ha,hh,fun t ht => (htl t ht).trans
    (mono (chord ⟨hl,hlu.le.trans hu⟩ ht)),fun t ht => (htr t ht).trans
    (mono (chord ⟨hl.trans hlu.le,hu⟩ ht)),rfl⟩,?_⟩
  change k * (_ / _) ≤ _ / _
  rw [← mul_div_assoc, div_le_div_iff₀ (ipos M hM) (ipos A hA)]
  have H := mul_le_mul_of_nonneg_left icomp (show 0 ≤ (u-l)*h/2 by positivity)
  linarith only [H]

/-- The extremal ratios for the explicit symmetric family have a limit below one
at integer scales. The two inequalities describe that limit without presupposing
that a maximizing triangle exists. -/
def H1 : Prop := ∃ C : ℝ, C < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop,
      (∀ s ∈ familyRatios (m : ℝ), s ≤ C+ε) ∧
      ∃ s ∈ familyRatios (m : ℝ), C-ε < s

/-- Geometric comparison. Each admissible polynomial triangle is matched up to
arbitrary loss at arbitrarily large integer scales in the explicit family.
The matching scales may depend on the triangle. -/
def H2 : Prop := ∀ r ∈ ratios, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ m : ℕ, N ≤ m ∧ ∃ s ∈ familyRatios (m : ℝ), r-ε < s

theorem main : H1 → H2 → type_of% @OMA.S_mo_441947.main := by
  rintro ⟨C,hC,hlim⟩ hgeom
  have mem := embed (A := Real.sqrt 2) (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]) quartic
  have ne : ratios.Nonempty := ⟨_,mem⟩
  have hbound (r : ℝ) (hr : r ∈ ratios) : r ≤ C := by
    by_contra! h
    have he : 0 < (r-C)/3 := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim _ he)
    obtain ⟨m,hm,s,hs,hlo⟩ := hgeom r hr _ he N
    linarith [(hN m hm).1 s hs]
  have bdd : BddAbove ratios := ⟨C,hbound⟩
  have sup_eq : sSup ratios = C := by
    refine le_antisymm (csSup_le ne hbound) ?_
    by_contra! h
    have he : 0 < C-sSup ratios := by linarith
    obtain ⟨m,hm,hle⟩ := ((hlim _ he).and (eventually_ge_atTop 2)).exists
    obtain ⟨s,hs,hlo⟩ := hm.2
    have h1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith [le_csSup bdd (embed h1 hs)]
  have pos : 0 ≤ C := (show (0 : ℝ) ≤ 5/6 by norm_num).trans (hbound _ mem)
  rw [sup_eq]
  refine ⟨hC, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro z hz
    let v := (C+z)/2
    have hm := (tendsto_nat_floor_atTop (α := ℝ)).eventually (hlim (C-v) (by dsimp [v]; linarith))
    have hratio : Tendsto (fun A : ℝ => (⌊A⌋₊ : ℝ)/A*v) atTop (𝓝 v) := by
      simpa using (tendsto_nat_floor_div_atTop (R := ℝ)).mul_const v
    filter_upwards [hm, (tendsto_order.mp hratio).1 z (show z < v by dsimp [v]; linarith),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_ge_atTop 2), eventually_gt_atTop (1:ℝ)] with A hm' hlt hfloor hA
    obtain ⟨s,hs,hvs⟩ := hm'.2
    have floor1 : (1:ℝ) < ⌊A⌋₊ := by exact_mod_cast (show 1 < ⌊A⌋₊ by omega)
    obtain ⟨s',hs',hle⟩ := scale_transfer floor1 (Nat.floor_le (by linarith : 0 ≤ A)) hs
    have hvs' : v ≤ s := by linarith
    exact ((hlt.trans_le (mul_le_mul_of_nonneg_left hvs' (by positivity))).trans_le hle).trans_le (le_csSup (bdd.mono (embed hA)) hs')
  · intro z hz
    filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
    by_cases hn : (familyRatios A).Nonempty
    · exact (csSup_le hn (fun r hr => hbound r (embed hA hr))).trans_lt hz
    · rw [not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]; exact pos.trans_lt hz

end OMA.R_mo_441947_R1
