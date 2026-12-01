import Mathlib

namespace PascalGrowthInterpolation

/-- An upper bound on the second moment improves a lower bound on a fractional moment. -/
theorem holder_mass {ι : Type*} (I : Finset ι) (w z : ι → ℝ) {s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) (hs : 0 < s) (hlt : s < 1) :
    (∑ i ∈ I, w i * z i) ≤
      (∑ i ∈ I, w i * z i ^ s) ^ (1 / (2-s)) *
      (∑ i ∈ I, w i * z i ^ 2) ^ ((1-s)/(2-s)) := by
  have hd : 0 < 1-s := by linarith
  have he : 0 < 2-s := by linarith
  let q := (2-s)/(1-s)
  have hq : 1 ≤ q := (le_div_iff₀ hd).2 (by linarith)
  have invq : q⁻¹ = (1-s)/(2-s) := by simp [q]
  have comp : 1-q⁻¹=1/(2-s) := by rw [invq]; field_simp; ring
  have expq : (1-s)*q = 2-s := by dsimp [q]; field_simp
  have addpow (x : ℝ) (hx : 0 ≤ x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      x^a*x^b=x^(a+b) := (Real.rpow_add_of_nonneg hx ha hb).symm
  have one (i : ι) : (w i*z i^s)*z i^(1-s)=w i*z i := by
    rw [mul_assoc,addpow _ (hz i) hs.le hd.le,show s+(1-s)=1 by ring,Real.rpow_one]
  have two (i : ι) : (w i*z i^s)*(z i^(1-s))^q=w i*z i^2 := by
    rw [mul_assoc,← Real.rpow_mul (hz i),expq,addpow _ (hz i) hs.le he.le,
      show s+(2-s)=(2:ℝ) by ring]
    norm_num
  simpa only [one,two,invq,comp,show 1-(1-s)/(2-s)=1/(2-s) by rw [← invq,comp]] using
    Real.inner_le_weight_mul_Lp_of_nonneg I hq (fun i => w i*z i^s) (fun i => z i^(1-s))
      (fun i => mul_nonneg (hw i) (Real.rpow_nonneg (hz i) _))
      (fun i => Real.rpow_nonneg (hz i) _)

/-- Conditional energy growth from a single child. -/
theorem child_energy {p a b : ℝ} (hp : 1/2 ≤ p) :
    p*(a+b)^2+(1-p)*|a-b|^2 ≤ 2*p*(a^2+b^2) := by
  rw [sq_abs]
  nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sq_nonneg (a-b))]

theorem fair_ten_certificate :
    (2 : ℕ)^190 * 562949953421312^43 < 12044155917091561^43 := by norm_num

#print axioms holder_mass
#print axioms child_energy
#print axioms fair_ten_certificate
end PascalGrowthInterpolation
