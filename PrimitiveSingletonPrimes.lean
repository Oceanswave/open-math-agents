import QuarticSingletonPrimes
namespace PowerfulEuclid.EqualityCase
open Filter Set
open scoped Topology

def shiftedHit (P:ℕ→ℕ→Prop) (a b:ℕ):Prop:=primitivePositive a b ∧ P (a+1) (b+1)
noncomputable def conditionalFraction (P:ℕ→ℕ→Prop) (H:ℕ):ℝ:=
  (Nat.card (Census H (shiftedHit P)):ℝ)/(Nat.card (Census H primitivePositive):ℝ)

theorem shifted_hits_le (P:ℕ→ℕ→Prop) (H:ℕ):Nat.card (Census H (shiftedHit P))≤Nat.card (Census (H+1) P):=by
  let shift:Census H (shiftedHit P)→Census (H+1) P:=fun u=>
    ⟨(⟨u.val.1.val+1,Nat.succ_lt_succ u.val.1.isLt⟩,⟨u.val.2.val+1,Nat.succ_lt_succ u.val.2.isLt⟩),u.property.2⟩
  apply Nat.card_le_card_of_injective shift
  intro u v e
  apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
  · exact Nat.succ.inj (congrArg (fun z:Census (H+1) P=>z.val.1.val) e)
  · exact Nat.succ.inj (congrArg (fun z:Census (H+1) P=>z.val.2.val) e)

theorem conditional_bound (P:ℕ→ℕ→Prop) {H:ℕ} (hp:0<H):conditionalFraction P H≤16*pairFraction P (H+1):=by
  have h:(0:ℝ)<H:=by exact_mod_cast hp
  have one:(1:ℝ)≤H:=by exact_mod_cast hp
  have base:=primitive_box_lower H
  have cp:0<(Nat.card (Census H primitivePositive):ℝ):=by nlinarith only [base,sq_pos_of_pos h]
  have hits:(Nat.card (Census H (shiftedHit P)):ℝ)≤(Nat.card (Census (H+1) P):ℝ):=by exact_mod_cast shifted_hits_le P H
  have box:((H:ℝ)+1)^2≤4*(H:ℝ)^2:=by
    have e:=pow_le_pow_left₀ (by positivity : 0≤(H:ℝ)+1) (by linarith only [one] : (H:ℝ)+1≤2*H) 2
    nlinarith only [e]
  have cap:((H:ℝ)+1)^2≤16*(Nat.card (Census H primitivePositive):ℝ):=by linarith only [box,base]
  unfold conditionalFraction pairFraction
  push_cast
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ cp (by positivity)).mpr
  calc
    _ ≤ (Nat.card (Census (H+1) P):ℝ)*(16*(Nat.card (Census H primitivePositive):ℝ)):=mul_le_mul hits cap (by positivity) (by positivity)
    _ = _:=by ring

theorem conditional_zero_of_zero {P:ℕ→ℕ→Prop} (zero:Tendsto (pairFraction P) atTop (𝓝 0)):Tendsto (conditionalFraction P) atTop (𝓝 0):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨H₀,small⟩:=Metric.tendsto_atTop.mp zero (ε/16) (by positivity)
  refine ⟨max 1 H₀,fun H late=>?_⟩
  have pos:0<H:=by omega
  have localBound:=small (H+1) (by omega)
  have nn:0≤pairFraction P (H+1):=by unfold pairFraction;positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn] at localBound
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤conditionalFraction P H by unfold conditionalFraction;positivity)]
  linarith only [conditional_bound P pos,localBound]
theorem primitive_singleton_density_zero (k lo:ℕ):
    Tendsto (conditionalFraction (fun x y=>¬manySingletons k lo x y)) atTop (𝓝 0):=
  conditional_zero_of_zero (singleton_prime_density_zero k lo)

#print axioms conditional_zero_of_zero
#print axioms primitive_singleton_density_zero
end PowerfulEuclid.EqualityCase
