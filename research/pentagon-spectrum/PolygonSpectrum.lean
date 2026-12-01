import Mathlib

open Real Set MeasureTheory

noncomputable section
namespace PolygonSpectrum

/-- Phase for a square of side c+d with the top-right triangle of leg d removed. -/
def phase (c d w : ℝ) := d*w + 2*arctan (c*w)

theorem phase_bijective {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    Function.Bijective (phase c d) := by
  have mono : StrictMono (phase c d) := by
    intro x y h
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hd)
      (mul_le_mul_of_nonneg_left (arctan_mono (mul_le_mul_of_nonneg_left h.le hc)) (by norm_num))
  refine ⟨mono.injective, fun z => ?_⟩
  let a := (z - π) / d
  let b := (z + π) / d
  have ha : d*a = z-π := by dsimp [a]; field_simp
  have hb : d*b = z+π := by dsimp [b]; field_simp
  have hab : a ≤ b := by dsimp [a,b]; exact div_le_div_of_nonneg_right (by linarith [pi_pos]) hd.le
  have cont : Continuous (phase c d) := by unfold phase; fun_prop
  have hza : phase c d a ≤ z := by unfold phase; linarith [arctan_lt_pi_div_two (c*a)]
  have hzb : z ≤ phase c d b := by unfold phase; linarith [neg_pi_div_two_lt_arctan (c*b)]
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc hab cont.continuousOn ⟨hza,hzb⟩
  exact ⟨w,hw⟩

/-- Constant on the full-width strip, then a shifted cosine. -/
def mode (c w x : ℝ) := cos (w * max (x-c) 0 + arctan (c*w))

def polygonOp (c d : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y in 0..min (c+d) (2*c+d-x), f y

theorem eigenmode {c d w : ℝ} {k : ℤ} (hc : 0 ≤ c) (hd : 0 < d) (hw : w ≠ 0)
    (h : phase c d w = π/2 + k*(2*π)) (x : ℝ) (hx : x ∈ Icc 0 (c+d)) :
    polygonOp c d (mode c w) x = w⁻¹ * mode c w x := by
  let b := arctan (c*w)
  let t := max (x-c) 0
  have ht : t ≤ d := max_le (by linarith [hx.2]) hd.le
  have cut : min (c+d) (2*c+d-x) = c+(d-t) := by
    dsimp [t]
    rcases le_total x c with h | h
    · rw [max_eq_right (by linarith),min_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith),min_eq_right (by linarith)]; ring
  have con : Continuous (mode c w) := by unfold mode; fun_prop
  have flat : (∫ y in 0..c, mode c w y) = c*cos b := by
    calc
      _ = ∫ _ in 0..c, cos b := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hc] at hy
        simp [mode,b,max_eq_right (sub_nonpos.mpr hy.2)]
      _ = _ := by simp
  have tail : (∫ y in c..c+(d-t), mode c w y) =
      w⁻¹ * (sin (w*(d-t)+b) - sin b) := by
    calc
      _ = ∫ y in c..c+(d-t), cos (w*(y-c)+b) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by linarith)] at hy
        simp [mode,b,max_eq_left (sub_nonneg.mpr hy.1)]
      _ = ∫ y in 0..d-t, cos (w*y+b) := by
        rw [intervalIntegral.integral_comp_sub_right (fun y => cos (w*y+b)) c]
        simp
      _ = _ := by rw [intervalIntegral.integral_comp_mul_add cos hw,integral_cos]; simp
  have turn : sin (w*(d-t)+b) = cos (w*t+b) := by
    have arg : w*(d-t)+b = π/2-(w*t+b)+k*(2*π) := by
      change d*w+2*b = _ at h
      linarith only [h, mul_sub w d t, mul_comm d w]
    rw [arg,sin_add_int_mul_two_pi,sin_pi_div_two_sub]
  have start : sin b = (c*w)*cos b := by
    exact (div_eq_iff (cos_arctan_pos _).ne').mp ((tan_eq_sin_div_cos b).symm.trans (tan_arctan _))
  unfold polygonOp
  rw [cut,← intervalIntegral.integral_add_adjacent_intervals (con.intervalIntegrable _ _)
      (con.intervalIntegrable _ _),flat,tail,turn,start]
  change _ = w⁻¹ * cos (w*t+b)
  field_simp
  ring

theorem frequency_eigenpair {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (k : ℤ) :
    ∃! w : ℝ, phase c d w = π/2+k*(2*π) ∧ w ≠ 0 ∧ mode c w 0 ≠ 0 ∧
      ∀ x ∈ Icc 0 (c+d), polygonOp c d (mode c w) x = w⁻¹ * mode c w x := by
  obtain ⟨hw₁,hw₂⟩ := phase_bijective hc hd
  obtain ⟨w,hw⟩ := hw₂ (π/2+k*(2*π))
  have nz : w ≠ 0 := by
    rintro rfl
    simp [phase] at hw
    have hk : (4*(k:ℝ)+1) ≠ 0 := by exact_mod_cast (show 4*k+1 ≠ 0 by omega)
    apply mul_ne_zero hk pi_pos.ne'
    linarith
  refine ⟨w,⟨hw,nz,?_,eigenmode hc hd nz hw⟩,fun v hv => hw₁ (hv.1.trans hw.symm)⟩
  simpa [mode,max_eq_right (neg_nonpos.mpr hc)] using (cos_arctan_pos (c*w)).ne'

/-- Every continuous eigenfunction of nonzero eigenvalue has the displayed form
and its reciprocal eigenvalue satisfies the phase equation. -/
theorem classify {c d w : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (hf : Continuous f) (nontrivial : ∃ x ∈ Icc 0 (c+d), f x ≠ 0)
    (he : ∀ x ∈ Icc 0 (c+d), f x = w * polygonOp c d f x) :
    (∃ k : ℤ, phase c d w = π/2+k*(2*π)) ∧
      ∃ A : ℝ, A ≠ 0 ∧ ∀ x ∈ Icc 0 (c+d), f x = A * mode c w x := by
  let b := arctan (c*w)
  let A := f c / cos b
  have cb : cos b ≠ 0 := (cos_arctan_pos _).ne'
  have Ac : A*cos b = f c := div_mul_cancel₀ _ cb
  have sb : sin b = (c*w)*cos b :=
    (div_eq_iff cb).mp ((tan_eq_sin_div_cos b).symm.trans (tan_arctan _))
  have flat (x : ℝ) (hx : x ∈ Icc 0 c) : f x = f c := by
    have H := he x ⟨hx.1,by linarith [hx.2]⟩
    have C := he c ⟨hc,by linarith⟩
    simp only [polygonOp,min_eq_left (by linarith [hx.2] : c+d ≤ 2*c+d-x)] at H
    simp only [polygonOp,min_eq_left (by linarith : c+d ≤ 2*c+d-c)] at C
    exact H.trans C.symm
  have right : f (c+d) = (c*w)*f c := by
    have H := he (c+d) ⟨by linarith,le_rfl⟩
    rw [polygonOp,show 2*c+d-(c+d) = c by ring,min_eq_right (by linarith)] at H
    have J : (∫ y in 0..c, f y) = ∫ _ in 0..c, f c :=
      intervalIntegral.integral_congr (by rw [uIcc_of_le hc]; exact fun y hy => flat y hy)
    rw [H,J]; simp; ring
  let p (t : ℝ) := f (c+t)
  let q (t : ℝ) := f (c+(d-t))
  have dp (t : ℝ) (ht : t ∈ Ioo 0 d) : HasDerivAt p (-w*q t) t := by
    have J := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := c+(d-t))
      (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have arg : HasDerivAt (fun u : ℝ => c+(d-u)) (-1) t := by convert ((hasDerivAt_id t).const_sub d).const_add c using 1 <;> rfl
    have D := (J.comp t arg).const_mul w
    have localEq : p =ᶠ[nhds t] fun u => w * ∫ y in 0..c+(d-u), f y := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have E := he (c+u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [polygonOp, min_eq_right (by linarith [hu.1]),show 2*c+d-(c+u) = c+(d-u) by ring] at E
    apply HasDerivAt.congr_of_eventuallyEq _ localEq
    simpa [Function.comp_def,q] using D
  have dq (t : ℝ) (ht : t ∈ Ioo 0 d) : HasDerivAt q (w*p t) t := by
    have D := (dp (d-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).comp t ((hasDerivAt_id t).const_sub d)
    simpa [q,p,Function.comp_def] using D
  let P (t : ℝ) := p t - A*cos (w*t+b)
  let Q (t : ℝ) := q t - A*sin (w*t+b)
  let energy (t : ℝ) := P t ^ 2 + Q t ^ 2
  have zero : energy 0 = 0 := by
    dsimp [energy,P,Q,p,q]
    simp only [mul_zero,zero_add,add_zero,sub_zero,right,sb]
    rw [show A * (c*w*cos b) = c*w*f c by rw [← Ac]; ring, Ac]
    ring
  have energyDeriv (t : ℝ) (ht : t ∈ Ioo 0 d) : HasDerivAt energy 0 t := by
    have arg : HasDerivAt (fun s : ℝ => w*s+b) w t := by simpa using ((hasDerivAt_id t).const_mul w).add_const b
    have D := (((dp t ht).sub (arg.cos.const_mul A)).pow 2).add (((dq t ht).sub (arg.sin.const_mul A)).pow 2)
    convert D using 1 <;> try rfl
    simp only [Pi.sub_apply]
    ring
  have pair (t : ℝ) (ht : t ∈ Icc 0 d) : p t = A*cos (w*t+b) ∧ q t = A*sin (w*t+b) := by
    have E : energy t = 0 := by
      rcases ht.1.eq_or_lt with h | h
      · simpa [← h] using zero
      have con : Continuous energy := by dsimp [energy,P,Q,p,q]; fun_prop
      obtain ⟨u,hu,H⟩ := exists_hasDerivAt_eq_slope energy (fun _ => 0) h con.continuousOn
        (fun x hx => energyDeriv x ⟨hx.1,hx.2.trans_le ht.2⟩)
      rw [zero,sub_zero,sub_zero] at H
      exact (div_eq_zero_iff.mp H.symm).resolve_right h.ne'
    change P t ^ 2 + Q t ^ 2 = 0 at E
    have ep : P t = 0 := by nlinarith [sq_nonneg (Q t),sq_nonneg (P t)]
    have eq : Q t = 0 := by nlinarith [sq_nonneg (P t),sq_nonneg (Q t)]
    exact ⟨sub_eq_zero.mp ep,sub_eq_zero.mp eq⟩
  have formula (x : ℝ) (hx : x ∈ Icc 0 (c+d)) : f x = A*mode c w x := by
    rcases le_total x c with h | h
    · simpa [mode,max_eq_right (sub_nonpos.mpr h),b] using (flat x ⟨hx.1,h⟩).trans Ac.symm
    · simpa [p,mode,max_eq_left (sub_nonneg.mpr h),b] using
        (pair (x-c) ⟨sub_nonneg.mpr h, by linarith [hx.2]⟩).1
  have nA : A ≠ 0 := by
    obtain ⟨x,hx,hn⟩ := nontrivial
    intro H
    exact hn (by simp [formula x hx,H])
  refine ⟨?_,A,nA,formula⟩
  obtain ⟨C,S⟩ := pair d ⟨hd.le,le_rfl⟩
  have C' : cos (w*d+b) = sin b := by
    apply mul_left_cancel₀ nA
    change f (c+d) = _ at C
    rw [← C,right,sb,← Ac]; ring
  have S' : sin (w*d+b) = cos b := by
    apply mul_left_cancel₀ nA
    simpa [q,Ac] using S.symm
  have phase_sin : sin (phase c d w) = 1 := by
    rw [show phase c d w = (w*d+b)+b by dsimp [phase,b]; ring,sin_add,C',S']
    nlinarith [sin_sq_add_cos_sq b]
  obtain ⟨k,hk⟩ := sin_eq_one_iff.mp phase_sin
  exact ⟨k,hk.symm⟩

#print axioms frequency_eigenpair
#print axioms classify
end PolygonSpectrum
