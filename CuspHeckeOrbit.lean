import CuspDistributionLimits
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset Filter Topology
private theorem exponential_weight (b:ℕ) [NeZero b] (a:ℤ) (n:ℕ) :
    cuspWeight b a n = Complex.exp (2*Real.pi*Complex.I*((n:ℂ)*(a:ℂ))/(b:ℂ)) := by
  simpa [cuspWeight] using (ZMod.stdAddChar_coe (N:=b) ((n:ℤ)*a))

private theorem orbit_weight (p b:ℕ) [NeZero p] [NeZero b] (a:ℤ) (n:ℕ) (j:ZMod p) :
    cuspWeight (p*b) (a+j.val*b) n = cuspWeight (p*b) a n * ZMod.stdAddChar ((n:ZMod p)*j) := by
  rw [exponential_weight,exponential_weight]
  have H:ZMod.stdAddChar ((n:ZMod p)*j) = cuspWeight p (j.val:ℤ) n:=by simp [cuspWeight]
  rw [H,exponential_weight,←Complex.exp_add]
  congr 1
  push_cast
  field_simp [show (p:ℂ)≠0 by exact_mod_cast NeZero.ne p, show (b:ℂ)≠0 by exact_mod_cast NeZero.ne b]

private theorem sum_character (p:ℕ) [NeZero p] (n:ℕ) :
    ∑j:ZMod p, ZMod.stdAddChar ((n:ZMod p)*j) = if p∣n then (p:ℂ) else 0 := by
  by_cases d:p∣n
  · simp [d,(ZMod.natCast_eq_zero_iff n p).mpr d]
  · rw [if_neg d]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (fun h=>d ((ZMod.natCast_eq_zero_iff n p).mp h)))

theorem coset_weight_sum (p b:ℕ) [NeZero p] [NeZero b] (a:ℤ) (n:ℕ) :
    ∑j:ZMod p, cuspWeight (p*b) (a+j.val*b) n =
    (p:ℂ)*(if p∣n then cuspWeight b a (n/p) else 0) := by
  simp_rw [orbit_weight]
  rw [←mul_sum,sum_character]
  by_cases d:p∣n
  · obtain ⟨k,rfl⟩:=d
    simp only [Nat.dvd_mul_right,if_true,Nat.mul_div_cancel_left _ (NeZero.pos p)]
    rw [mul_comm,exponential_weight,exponential_weight]
    congr 2
    push_cast
    field_simp [show (p:ℂ)≠0 by exact_mod_cast NeZero.ne p, show (b:ℂ)≠0 by exact_mod_cast NeZero.ne b]
  · simp [d]

theorem cusp_hecke_period (est:halfDiskEstimate) {p:ℕ} (prime:p.Prime) (odd:p≠2)
    (b:ℕ) [NeZero b] (a:ℤ) [NeZero p] :
    (∑j:ZMod p, periodValue (cuspWeight (p*b) (a+j.val*b))) +
      periodValue (cuspWeight b ((p:ℤ)*a)) =
      (arithmeticTrace p:ℂ)*periodValue (cuspWeight b a) := by
  let w:=cuspWeight b a
  let u:=fun n:ℕ=>if p∣n then w (n/p) else 0
  have vp:(fun n:ℕ=>w (p*n))=cuspWeight b ((p:ℤ)*a):=by
    ext n
    simp [w,cuspWeight,mul_assoc,mul_comm]
  have up:∀n:ℕ,u (n % (p*b))=u n:=by
    intro n
    have dv:p∣n%(p*b) ↔ p∣n:=Nat.dvd_mod_iff (dvd_mul_right p b)
    by_cases h:p∣n
    · obtain ⟨k,rfl⟩:=h
      simp only [u,w,Nat.mul_mod_mul_left,Nat.dvd_mul_right,if_true,Nat.mul_div_cancel_left _ prime.pos,cuspWeight_period]
    · simp only [u,dv,h,if_false]
  have U:=(periodic_sum_tends est (Nat.mul_pos prime.pos (NeZero.pos b)) u up).const_mul (p:ℂ)
  have orb:=tendsto_finsetSum (s:=Finset.univ) (fun (j:ZMod p) _ =>
    (cusp_ordinary_and_radial est (p*b) (a+j.val*b)).1)
  have eq:(∑j:ZMod p,periodValue (cuspWeight (p*b) (a+j.val*b)))=p*periodValue u:=by
    apply tendsto_nhds_unique orb
    apply U.congr
    intro N
    simp only [weightedSum]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [←sum_mul,coset_weight_sum]
    dsimp only [w,u]
    ring
  rw [eq,←vp]
  exact distribution_limit est prime odd (NeZero.pos b) w (cuspWeight_period b a)
#print axioms cusp_hecke_period
end PowerfulEuclid.CoefficientGrowth.GaussianShells
