import QuarticPeriodConcentration
namespace PowerfulEuclid.EqualityCase
open Filter Set
open scoped Topology

theorem census_complements (H:ℕ) (P:ℕ→ℕ→Prop):
    Nat.card (Census H P)+Nat.card (Census H (fun x y=>¬P x y))=H^2:=by
  classical
  let Q:=fun z:Fin H × Fin H=>P z.1.val z.2.val
  have eq:=Nat.card_congr (Equiv.sumCompl Q)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fin] at eq
  simpa only [pow_two] using eq

theorem pair_fraction_complement {H:ℕ} (hp:0<H) (P:ℕ→ℕ→Prop):
    pairFraction P H+pairFraction (fun x y=>¬P x y) H=1:=by
  unfold pairFraction
  rw [←add_div,←Nat.cast_add,census_complements,Nat.cast_pow,div_self (by exact_mod_cast (pow_ne_zero 2 hp.ne'))]

theorem periodic_box_upper {M H:ℕ} (mp:0<M) (hp:0<H) {P:ℕ→ℕ→Prop} (stable:Stable M P):
    pairFraction P H≤(1+(M:ℝ)/H)^2*pairFraction P M:=by
  let k:=H/M+1
  have bound:k*M≤H+M:=by
    dsimp[k];rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self H M) M
  have fits:H≤k*M:=by
    have rem:=Nat.mod_lt H mp
    have decomp:=Nat.mod_add_div H M
    dsimp[k];rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (H/M)];omega
  have card:=census_box_bound (k:=k) mp fits stable (fun _ _ h=>h)
  have qpos:(0:ℝ)<M:=by exact_mod_cast mp
  have hpos:(0:ℝ)<H:=by exact_mod_cast hp
  have rel:(k:ℝ)*(M:ℝ)≤H+M:=by exact_mod_cast bound
  have near:((k:ℝ)*(M:ℝ))^2≤((H:ℝ)+M)^2:=pow_le_pow_left₀ (by positivity) rel _
  have cnt:(Nat.card (Census H P):ℝ)≤(k:ℝ)^2*(Nat.card (Census M P):ℝ):=by exact_mod_cast card
  unfold pairFraction
  rw [show 1+(M:ℝ)/H=((H:ℝ)+M)/H by field_simp]
  rw [div_pow,←mul_div_mul_comm]
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (mul_pos (sq_pos_of_pos hpos) (sq_pos_of_pos qpos))).mpr
  have a:=mul_le_mul_of_nonneg_right cnt (sq_nonneg (M:ℝ))
  have b:=mul_le_mul_of_nonneg_right near (Nat.cast_nonneg (α:=ℝ) (Nat.card (Census M P)))
  have almost:(Nat.card (Census H P):ℝ)*(M:ℝ)^2≤((H:ℝ)+M)^2*(Nat.card (Census M P):ℝ):=by nlinarith only [a,b]
  nlinarith only [mul_le_mul_of_nonneg_right almost (sq_nonneg (H:ℝ))]

theorem periodic_box_error {M H:ℕ} (mp:0<M) (hp:0<H) {P:ℕ→ℕ→Prop} (stable:Stable M P):
    |pairFraction P H-pairFraction P M|≤(1+(M:ℝ)/H)^2-1:=by
  let Q:=fun x y=>¬P x y
  have ns:Stable M Q:=fun a b=>not_congr (stable a b)
  have upper:=periodic_box_upper mp hp stable
  have lower:=periodic_box_upper mp hp ns
  have p:=pair_fraction_complement mp P
  have h:=pair_fraction_complement hp P
  have A:0≤pairFraction P M:=by unfold pairFraction;positivity
  have B:0≤pairFraction Q M:=by unfold pairFraction;positivity
  change pairFraction P M+pairFraction Q M=1 at p
  change pairFraction P H+pairFraction Q H=1 at h
  let c:ℝ:=(1+(M:ℝ)/H)^2-1
  have nn:0≤c:=by
    have t:0≤(M:ℝ)/H:=by positivity
    dsimp[c];nlinarith only [t,sq_nonneg ((M:ℝ)/H)]
  have p1:pairFraction P M≤1:=by linarith
  have q1:pairFraction Q M≤1:=by linarith
  apply abs_le.mpr
  constructor
  · have eq:=mul_le_mul_of_nonneg_left q1 nn
    dsimp[c] at eq
    linarith only [lower,p,h,eq]
  · have eq:=mul_le_mul_of_nonneg_left p1 nn
    dsimp[c] at eq
    linarith only [upper,eq]

theorem periodic_box_limit {M:ℕ} (mp:0<M) {P:ℕ→ℕ→Prop} (stable:Stable M P):
    Tendsto (pairFraction P) atTop (𝓝 (pairFraction P M)):=by
  have ratio:Tendsto (fun H:ℕ=>(M:ℝ)/(H:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eps:Tendsto (fun H:ℕ=>(1+(M:ℝ)/H)^2-1) atTop (𝓝 0):=by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add ratio).pow 2).sub (tendsto_const_nhds (x:=(1:ℝ)))
  apply Metric.tendsto_atTop.mpr
  intro ε e
  obtain ⟨K,small⟩:=Metric.tendsto_atTop.mp eps ε e
  refine ⟨max 1 K,fun H late=>?_⟩
  have dist:=small H (by omega)
  rw [Real.dist_eq,sub_zero] at dist
  rw [Real.dist_eq]
  exact (periodic_box_error mp (by omega) stable).trans_lt ((le_abs_self _).trans_lt dist)

#print axioms periodic_box_upper
#print axioms periodic_box_error
#print axioms periodic_box_limit
end PowerfulEuclid.EqualityCase

