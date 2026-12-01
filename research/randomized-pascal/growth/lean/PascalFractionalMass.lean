import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PascalFractionalMass

/-- A pathwise cap makes a first-moment lower bound useful for fractional moments. -/
theorem chord {s x B : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hx : 0 ≤ x)
    (hB : x ≤ B) : B ^ (s - 1) * x ≤ x ^ s := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hs.ne']
  calc
    B ^ (s - 1) * x ≤ x ^ (s - 1) * x :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hB (by linarith)) hx.le
    _ = x ^ s := by rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']

/-- Unnormalized nonnegative outcome weights suffice for the block interpolation. -/
theorem block_bound {ι : Type*} (I : Finset ι) (w Z : ι → ℝ)
    {s B a d : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < a) (hB : 0 < B)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hZ : ∀ i ∈ I, 0 ≤ Z i ∧ Z i ≤ B * a)
    (hdrift : d * a ≤ ∑ i ∈ I, w i * Z i) :
    d * B ^ (s - 1) * a ^ s ≤ ∑ i ∈ I, w i * Z i ^ s := by
  calc
    d * B ^ (s - 1) * a ^ s = (B * a) ^ (s - 1) * (d * a) := by
      rw [Real.mul_rpow hB.le ha.le, Real.rpow_sub_one ha.ne']
      field_simp
    _ ≤ (B * a) ^ (s - 1) * (∑ i ∈ I, w i * Z i) :=
      mul_le_mul_of_nonneg_left hdrift (Real.rpow_nonneg (mul_pos hB ha).le _)
    _ = ∑ i ∈ I, w i * ((B * a) ^ (s - 1) * Z i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ I, w i * Z i ^ s := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (chord hs hs' (hZ i hi).1 (hZ i hi).2) (hw i hi)

/-- Independent two-point variables separate on the two opposite coin outcomes. -/
theorem two_coin_separation {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (u v U V : ℝ) :
    p * (1-p) * ((U-u)+(V-v)) ≤
      (1-p)^2 * |u-v| + p*(1-p)*|U-v| + p*(1-p)*|u-V| + p^2*|U-V| := by
  have h := mul_le_mul_of_nonneg_left
    (show (U-u)+(V-v) ≤ |U-v| + |u-V| by
      linarith [le_abs_self (U-v), neg_le_abs (u-V)])
    (mul_nonneg hp (sub_nonneg.mpr hp'))
  nlinarith [mul_nonneg (sq_nonneg (1-p)) (abs_nonneg (u-v)),
    mul_nonneg (sq_nonneg p) (abs_nonneg (U-V))]

/-- The positive root selects a potential combining row mass and total variation. -/
theorem mass_variation_drift {p r : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hr : 0 < r) (hroot : r^2 = 2*p^2*r + 4*p*(1-p))
    (M V nextM nextV : ℝ)
    (hm : nextM = 2*p*M + (1-p)*V)
    (hv : 4*p*(1-p)*M - 2*p*(1-p)*V ≤ nextV) :
    let a := (1-p)/(r+2*p*(1-p))
    r*(M+a*V) ≤ nextM+a*nextV := by
  dsimp only
  have hd : 0 < r+2*p*(1-p) := by positivity
  have ha : 0 ≤ (1-p)/(r+2*p*(1-p)) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hv ha
  rw [hm]
  have heq : r*(M+(1-p)/(r+2*p*(1-p))*V) =
      2*p*M+(1-p)*V + (1-p)/(r+2*p*(1-p))*(4*p*(1-p)*M-2*p*(1-p)*V) := by
    let B := r+2*p*(1-p)
    change r*(M+(1-p)/B*V) = 2*p*M+(1-p)*V + (1-p)/B*(4*p*(1-p)*M-2*p*(1-p)*V)
    have hn : B ≠ 0 := hd.ne'
    field_simp [hn]
    dsimp only [B]
    linear_combination M*hroot
  linarith

end PascalFractionalMass
