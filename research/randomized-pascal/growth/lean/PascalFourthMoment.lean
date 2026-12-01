import Mathlib

/-! A four-power estimate for a sum-or-absolute-difference update of two entries. -/
namespace PascalFourthMoment

def update (p a b : ℝ) := p*(a+b)^4 + (1-p)*|a-b|^4

noncomputable def rate (p : ℝ) := Real.sqrt (1+32*p*(1-p))-1

noncomputable def critical : ℝ := (4-Real.sqrt 10)/8

lemma abs_pow_four (x : ℝ) : |x|^4 = x^4 := by
  rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]

/-- The defect of the local fourth-moment inequality is a square at the indicated rate. -/
theorem identity (p a b r : ℝ) :
    (2-r)*(2*update p a b-r*(a^4+b^4)) =
      ((2-r)*(a^2+b^2)-4*(1-2*p)*a*b)^2 +
      ((2-r)*(8+2*r)-16*(1-2*p)^2)*a^2*b^2 := by
  rw [update,abs_pow_four]
  ring

theorem low_pair {p : ℝ} (hp : 0≤p) (hh : p<1/2) (a b : ℝ) :
    rate p*(a^4+b^4) ≤ 2*update p a b := by
  have root := Real.sq_sqrt (show 0≤1+32*p*(1-p) by nlinarith [mul_nonneg hp (by linarith : 0≤1-p)])
  have pos := Real.sqrt_nonneg (1+32*p*(1-p))
  have lt : rate p < 2 := by
    unfold rate
    nlinarith [sq_pos_of_ne_zero (show 2*p-1≠0 by linarith)]
  have coeff : (2-rate p)*(8+2*rate p)-16*(1-2*p)^2=0 := by unfold rate; nlinarith
  have eq := identity p a b (rate p)
  rw [coeff,zero_mul,zero_mul,add_zero] at eq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (eq.symm ▸ sq_nonneg _) (by linarith : 0<2-rate p))

theorem high_pair {p a b : ℝ} (hp : 1/2≤p) (ha : 0≤a) (hb : 0≤b) :
    2*(a^4+b^4) ≤ 2*update p a b := by
  rw [update,abs_pow_four]
  nlinarith [mul_nonneg (by linarith : 0≤2*p-1)
    (mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg a) (sq_nonneg b))),
    sq_nonneg (a*b)]

theorem rate_gt_one {p : ℝ} (h : critical<p) (hh : p<1/2) : 1<rate p := by
  have base := Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
  have plus : 0 < Real.sqrt 10 + (4-8*p) := by linarith [Real.sqrt_nonneg 10]
  have minus : 0 < Real.sqrt 10 - (4-8*p) := by unfold critical at h; linarith
  have large : 2^2 < 1+32*p*(1-p) := by nlinarith [mul_pos plus minus]
  unfold rate
  have sq := Real.sq_sqrt (show 0≤1+32*p*(1-p) by linarith)
  nlinarith [Real.sqrt_nonneg (1+32*p*(1-p))]

/-- At the threshold every nonzero pair of integer entries gives strict gain. -/
theorem critical_pair {a b : ℕ} (h : a≠0 ∨ b≠0) :
    (a:ℝ)^4+(b:ℝ)^4 < 2*update critical a b := by
  have irr : Irrational (Real.sqrt 10) := by decide +kernel
  have ne : (a:ℝ)^2+(b:ℝ)^2-Real.sqrt 10*a*b ≠ 0 := by
    by_cases ha : a=0
    · subst a; simp_all
    by_cases hb : b=0
    · subst b; simp_all
    intro bad
    apply irr
    refine ⟨((a:ℚ)^2+(b:ℚ)^2)/(a*b),?_⟩
    push_cast
    apply (div_eq_iff (by positivity : (a:ℝ)*(b:ℝ)≠0)).2
    nlinarith only [bad]
  have eq := identity critical a b 1
  unfold critical at eq
  have rt := Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
  have coeff : (2-(1:ℝ))*(8+2*1)-16*(1-2*((4-Real.sqrt 10)/8))^2=0 := by nlinarith
  rw [coeff,zero_mul,zero_mul,add_zero] at eq
  unfold critical
  nlinarith only [eq,sq_pos_of_ne_zero ne]

/-- Sum of the conditional child moments along a row, including the right boundary. -/
noncomputable def children (p a : ℝ) : List ℝ → ℝ
  | [] => update p a 0
  | b::l => update p a b + children p b l

theorem row_bound {p r : ℝ}
    (pair : ∀ a b : ℝ, 0≤a → 0≤b → r*(a^4+b^4) ≤ 2*update p a b)
    (row : List ℝ) (nonneg : ∀ a ∈ row, 0≤a) :
    r*(row.map (·^4)).sum ≤ children p 0 row := by
  have aux (l : List ℝ) (h : ∀ b ∈ l, 0≤b) (a : ℝ) (ha : 0≤a) :
      r*(a^4+2*(l.map (·^4)).sum) ≤ 2*children p a l := by
    induction l generalizing a with
    | nil => simpa [children] using pair a 0 ha le_rfl
    | cons b l ih =>
      have hb := h b (by simp)
      have old := ih (fun x hx => h x (by simp [hx])) b hb
      have next := pair a b ha hb
      simp only [List.map_cons, List.sum_cons, children]
      linarith only [old,next]
  have last := aux row nonneg 0 le_rfl
  simp only [zero_pow (by decide : 4≠0), zero_add] at last
  linarith only [last]

#print axioms row_bound
#print axioms low_pair
#print axioms high_pair
#print axioms rate_gt_one
#print axioms critical_pair
end PascalFourthMoment
