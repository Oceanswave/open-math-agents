import Mathlib

namespace PascalGrowthRate

/-- The even extension of an increasing convex function on the positive half-line. -/
theorem even_extension {f : ℝ → ℝ} (inc : MonotoneOn f (Set.Ici 0))
    (cv : ConvexOn ℝ (Set.Ici 0) f) : ConvexOn ℝ Set.univ (fun x => f |x|) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have size : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  exact (inc (Set.mem_Ici.mpr (abs_nonneg (a*x+b*y))) (Set.mem_Ici.mpr (by positivity : 0 ≤ a*|x|+b*|y|)) size).trans
    (cv.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab)

/-- Symmetric spreading increases the sum of two measurements of a convex observable. -/
theorem spread {F : ℝ → ℝ} (cv : ConvexOn ℝ Set.univ F)
    (b : ℝ) {a A : ℝ} (ha : 0≤a) (h : a≤A) :
    F (b+a)+F (b-a) ≤ F (b+A)+F (b-A) := by
  by_cases z : A=0
  · have e : a=0 := by linarith
    simp [e,z]
  have pos : 0<A := lt_of_le_of_ne (ha.trans h) (Ne.symm z)
  let t := (A+a)/(2*A)
  have t0 : 0≤t := by dsimp [t]; positivity
  have t1 : t≤1 := by dsimp [t];apply (div_le_iff₀ (by positivity)).mpr;linarith
  have ht : (2*A)*t=A+a := by dsimp [t];field_simp
  have plus : t*(b+A)+(1-t)*(b-A)=b+a := by linarith only [ht]
  have minus : (1-t)*(b+A)+t*(b-A)=b-a := by linarith only [ht]
  have lo := cv.2 (Set.mem_univ (b+A)) (Set.mem_univ (b-A)) t0 (sub_nonneg.mpr t1)
    (show t+(1-t)=1 by ring)
  have hi := cv.2 (Set.mem_univ (b+A)) (Set.mem_univ (b-A)) (sub_nonneg.mpr t1) t0
    (show (1-t)+t=1 by ring)
  simp only [smul_eq_mul] at lo hi
  rw [plus] at lo
  rw [minus] at hi
  linarith only [lo,hi]

/-- A randomized child increases in increasing convex order as either parent increases. -/
theorem child_mono {f : ℝ → ℝ} (inc : MonotoneOn f (Set.Ici 0))
    (cv : ConvexOn ℝ (Set.Ici 0) f) {p a A b : ℝ}
    (hp : 1/2≤p) (hp' : p≤1) (ha : 0≤a) (hb : 0≤b) (h : a≤A) :
    p*f (b+a)+(1-p)*f |b-a| ≤ p*f (b+A)+(1-p)*f |b-A| := by
  have s := spread (even_extension inc cv) b ha h
  simp only [abs_of_nonneg (add_nonneg hb ha),abs_of_nonneg (add_nonneg hb (ha.trans h))] at s
  have k := inc (add_nonneg hb ha) (add_nonneg hb (ha.trans h)) (add_le_add_right h b)
  linarith only [mul_le_mul_of_nonneg_left s (show 0≤1-p by linarith),
    mul_le_mul_of_nonneg_left k (show 0≤2*p-1 by linarith)]

/-- Summing a sublinear window observable bounds its total between the constant-row
and unit-seed coefficients, independently of the parent row length. -/
theorem window_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : (κ → NNReal) → NNReal) (z : F 0=0) (subadd : ∀ x y, F (x+y) ≤ F x+F y)
    (hom : ∀ c : NNReal, ∀ x, F (c • x)=c*F x) (w : ι → κ → NNReal)
    (M : NNReal) (mass : ∀ j, ∑ i, w i j=M) :
    M*F (fun _ => 1) ≤ ∑ i, F (w i) ∧
      ∑ i, F (w i) ≤ M*∑ j, F (Pi.single j 1) := by
  classical
  have lower := Finset.le_sum_of_subadditive F z.le subadd Finset.univ w
  have total : (∑ i, w i)=M • (fun _ : κ => (1 : NNReal)) := by
    funext j
    simpa [Finset.sum_apply] using mass j
  rw [total,hom] at lower
  refine ⟨lower,?_⟩
  have piece (x : κ → NNReal) : F x ≤ ∑ j, x j*F (Pi.single j 1) := by
    have parts : (∑ j, x j • Pi.single j (1 : NNReal))=x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    have h := Finset.le_sum_of_subadditive F z.le subadd Finset.univ
      (fun j => x j • Pi.single j (1 : NNReal))
    simpa only [parts,hom] using h
  calc
    _ ≤ ∑ i, ∑ j, w i j * F (Pi.single j 1) := Finset.sum_le_sum fun i _ => piece (w i)
    _ = ∑ j, (∑ i, w i j)*F (Pi.single j 1) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [mass,Finset.mul_sum]

/-- Exact comparison for the depth-nine fractional moment at exponent 9/16. -/
theorem half_nine_certificate : (2 : ℕ)^63 * 1099511627776^16 < 16970742016419^16 := by
  norm_num

#print axioms half_nine_certificate
#print axioms window_bounds
#print axioms child_mono
end PascalGrowthRate
