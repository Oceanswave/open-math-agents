import PositiveCoprimeBoxes
namespace PowerfulEuclid.EqualityCase
open Filter Set
open scoped Topology

def primitiveHit (a b:ℕ):Prop:=primitivePositive a b ∧ powerfulPair (a+1) (b+1)
noncomputable def primitivePowerfulDensity (H:ℕ):ℝ:=
  (Nat.card (Census H primitiveHit):ℝ)/(Nat.card (Census H primitivePositive):ℝ)

theorem primitive_hits_le (H:ℕ):Nat.card (Census H primitiveHit)≤Nat.card (Census (H+1) powerfulPair):=by
  let shift:Census H primitiveHit→Census (H+1) powerfulPair:=fun u=>
    ⟨(⟨u.val.1.val+1,Nat.succ_lt_succ u.val.1.isLt⟩,⟨u.val.2.val+1,Nat.succ_lt_succ u.val.2.isLt⟩),u.property.2⟩
  apply Nat.card_le_card_of_injective shift
  intro u v e
  apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
  · exact Nat.succ.inj (congrArg (fun z:Census (H+1) powerfulPair=>z.val.1.val) e)
  · exact Nat.succ.inj (congrArg (fun z:Census (H+1) powerfulPair=>z.val.2.val) e)

theorem primitive_powerful_bound {H:ℕ} (hp:0<H):primitivePowerfulDensity H≤16*powerfulDensity (H+1):=by
  have h:(0:ℝ)<H:=by exact_mod_cast hp
  have one:(1:ℝ)≤H:=by exact_mod_cast hp
  have base:=primitive_box_lower H
  have cp:0<(Nat.card (Census H primitivePositive):ℝ):=by nlinarith only [base,sq_pos_of_pos h]
  have hits:(Nat.card (Census H primitiveHit):ℝ)≤(Nat.card (Census (H+1) powerfulPair):ℝ):=by exact_mod_cast primitive_hits_le H
  have box:((H:ℝ)+1)^2≤4*(H:ℝ)^2:=by
    have e:=pow_le_pow_left₀ (by positivity : 0≤(H:ℝ)+1) (by linarith only [one] : (H:ℝ)+1≤2*H) 2
    nlinarith only [e]
  have cap:((H:ℝ)+1)^2≤16*(Nat.card (Census H primitivePositive):ℝ):=by linarith only [box,base]
  unfold primitivePowerfulDensity powerfulDensity
  push_cast
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ cp (by positivity)).mpr
  calc
    _ ≤ (Nat.card (Census (H+1) powerfulPair):ℝ)*(16*(Nat.card (Census H primitivePositive):ℝ)):=mul_le_mul hits cap (by positivity) (by positivity)
    _ = _:=by ring

theorem primitive_powerful_density_zero:Tendsto primitivePowerfulDensity atTop (𝓝 0):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨H₀,small⟩:=Metric.tendsto_atTop.mp powerful_density_zero (ε/16) (by positivity)
  refine ⟨max 1 H₀,fun H late=>?_⟩
  have pos:0<H:=by omega
  have localBound:=small (H+1) (by omega)
  have nn:0≤powerfulDensity (H+1):=by unfold powerfulDensity;positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn] at localBound
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤primitivePowerfulDensity H by unfold primitivePowerfulDensity;positivity)]
  linarith only [primitive_powerful_bound pos,localBound]
#print axioms primitive_hits_le
#print axioms primitive_powerful_bound
#print axioms primitive_powerful_density_zero
end PowerfulEuclid.EqualityCase

