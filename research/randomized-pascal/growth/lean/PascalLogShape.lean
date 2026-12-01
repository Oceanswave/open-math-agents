import Mathlib
/-! Finite inequalities for the logarithmic mass and normalized variation of a Bernoulli row. -/
namespace PascalLogShape
/-- Averaging the logarithm over two independent Bernoulli updates. -/
private noncomputable def two (p a x y : ℝ) :=
  (1-p)^2*Real.log a+p*(1-p)*(Real.log (a+x)+Real.log (a+y))+p^2*Real.log (a+x+y)

/-- Transferring mass to the more extreme of two weights lowers their conditional log mean. -/
theorem compress {p a x y x' y' : ℝ} (p0 : 0≤p) (p1 : p≤1) (a0 : 0<a)
    (x0 : 0≤x) (y0 : 0≤y) (x'0 : 0≤x') (y'0 : 0≤y') (hs : x'+y'=x+y) (hp : x'*y'≤x*y) :
    two p a x' y' ≤ two p a x y := by
  have prod : (a+x')*(a+y') ≤ (a+x)*(a+y) := by nlinarith [congrArg (a*·) hs]
  have log := Real.log_le_log (mul_pos (by linarith : 0<a+x') (by linarith : 0<a+y')) prod
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at log
  have keep : a+x'+y'=a+x+y := by linarith
  unfold two
  rw [keep]
  linarith only [mul_le_mul_of_nonneg_left log (mul_nonneg p0 (sub_nonneg.mpr p1))]

/-- With cap one, one of the new weights reaches an endpoint. -/
theorem push_to_cap {p a x y : ℝ} (p0 : 0≤p) (p1 : p≤1) (a0 : 0<a)
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    two p a (min 1 (x+y)) (max 0 (x+y-1)) ≤ two p a x y := by
  rcases le_total (x+y) 1 with h|h
  · rw [min_eq_right h,max_eq_left (by linarith)]
    apply compress p0 p1 a0 hx.1 hy.1 (add_nonneg hx.1 hy.1) le_rfl (by ring)
    simpa using mul_nonneg hx.1 hy.1
  · rw [min_eq_left h,max_eq_right (by linarith)]
    apply compress p0 p1 a0 hx.1 hy.1 zero_le_one (by linarith) (by ring)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]

/-- Conditional reciprocal Jensen bound, using only a finite weighted mean bound. -/
theorem reciprocal_of_mean {ι : Type*} (s : Finset ι) (w d : ι → ℝ) {B : ℝ}
    (hB : 0<B) (hw : ∀ i∈s, 0≤w i) (hd : ∀ i∈s, 0<d i)
    (total : ∑ i∈s,w i=1) (mean : ∑ i∈s,w i*d i≤B) :
    1/B ≤ ∑ i∈s,w i/d i := by
  have bound (i : ι) (hi : i∈s) : w i*(2*B-d i)≤B^2*(w i/d i) := by
    have den := hd i hi
    rw [←mul_div_assoc,le_div_iff₀ den]
    nlinarith [mul_nonneg (hw i hi) (sq_nonneg (B-d i))]
  have v := Finset.sum_le_sum bound
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,total,one_mul] at v
  apply (div_le_iff₀ hB).mpr
  nlinarith [mul_pos hB (show 0<B by exact hB)]

/-- The mixed neighboring outcomes supply at least the sum of their two ranges. -/
theorem opposite_gaps (l r L R : ℝ) : (L-l)+(R-r) ≤ |L-r|+|l-R| := by
  linarith [le_abs_self (L-r),neg_le_abs (l-R)]

/-- For fixed ordinary and exceptional head counts, the mass ratio at intermediate
shape is the affine interpolation of the two neighboring flat-row ratios. -/
theorem interpolation (t : ℝ) (k j b : ℕ) (hk : 1/(k+2:ℝ)≤t) (hu : t≤1/(k+1:ℝ)) (hb : b≤1) :
    let lo : ℝ := 1/(k+2)
    let hi : ℝ := 1/(k+1)
    let u := (t-lo)/(hi-lo)
    (1-u)*Real.log (2*(1+j+b)/(k+2))+u*Real.log (2*(1+j)/(k+1)) ≤
      Real.log (2*(t*(1+j)+(1-(k+1)*t)*b)) := by
  dsimp only
  let lo : ℝ := 1/(k+2)
  let hi : ℝ := 1/(k+1)
  let u := (t-lo)/(hi-lo)
  have kh : lo<hi := by dsimp [lo,hi];exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have u0 : 0≤u := div_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr kh.le)
  have u1 : u≤1 := (div_le_one (sub_pos.mpr kh)).mpr (by dsimp [hi,lo] at *;linarith)
  let A : ℝ := 2*(1+j+b)/(k+2)
  let C : ℝ := 2*(1+j)/(k+1)
  have mix : (1-u)*A+u*C=2*(t*(1+j)+(1-(k+1)*t)*b) := by
    dsimp [A,C,u,lo,hi]
    field_simp
    ring
  have conc := strictConcaveOn_log_Ioi.concaveOn.2 (show A∈Set.Ioi (0:ℝ) by change 0<A;dsimp [A];positivity)
    (show C∈Set.Ioi (0:ℝ) by change 0<C;dsimp [C];positivity) (sub_nonneg.mpr u1) u0 (show 1-u+u=1 by ring)
  simp only [smul_eq_mul,mix] at conc
  exact conc
end PascalLogShape
