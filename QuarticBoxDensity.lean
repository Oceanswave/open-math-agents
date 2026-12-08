import QuarticSieveFractions
namespace PowerfulEuclid.EqualityCase
open OMA.S_mo_191889 Filter Set
open scoped Topology

def powerfulPair (x y:ℕ):Prop:=IsPowerful (x^4+y^4)

theorem powerful_passes {x y:ℕ} (power:powerfulPair x y) {ps:List ℕ} (h:∀p∈ps,splitPrime p):sievePass ps x y:=by
  induction ps with
  | nil=>trivial
  | cons p ps ih=>
    refine ⟨?_,ih (fun q hq=>h _ (List.mem_cons_of_mem _ hq))⟩
    intro fail
    exact fail.2 (power.2 p (h _ List.mem_cons_self).1 (by simpa using fail.1))

theorem census_box_bound {H M k:ℕ} (mp:0<M) (fits:H≤k*M) {P Q:ℕ→ℕ→Prop}
    (stable:Stable M Q) (passes:∀x y,P x y→Q x y):
    Nat.card (Census H P)≤k^2*Nat.card (Census M Q):=by
  let project (z:Census H P):(Fin k × Fin k) × Census M Q:=
    ((⟨z.val.1.val/M,(Nat.div_lt_iff_lt_mul mp).mpr (z.val.1.isLt.trans_le fits)⟩,
      ⟨z.val.2.val/M,(Nat.div_lt_iff_lt_mul mp).mpr (z.val.2.isLt.trans_le fits)⟩),
      ⟨(⟨z.val.1.val%M,Nat.mod_lt _ mp⟩,⟨z.val.2.val%M,Nat.mod_lt _ mp⟩),
        (stable (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm).mp (passes _ _ z.property)⟩)
  have inj:Function.Injective project:=by
    intro a b eq
    have d1:=congrArg (fun w:(Fin k × Fin k) × Census M Q=>w.1.1.val) eq
    have d2:=congrArg (fun w:(Fin k × Fin k) × Census M Q=>w.1.2.val) eq
    have m1:=congrArg (fun w:(Fin k × Fin k) × Census M Q=>w.2.val.1.val) eq
    have m2:=congrArg (fun w:(Fin k × Fin k) × Census M Q=>w.2.val.2.val) eq
    dsimp [project] at d1 d2 m1 m2
    apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · simpa only [Nat.mod_add_div] using congrArg₂ (fun u v:ℕ=>u+M*v) m1 d1
    · simpa only [Nat.mod_add_div] using congrArg₂ (fun u v:ℕ=>u+M*v) m2 d2
  simpa only [Nat.card_prod,Nat.card_fin,pow_two] using Nat.card_le_card_of_injective project inj

noncomputable def powerfulDensity (H:ℕ):ℝ:=(Nat.card (Census H powerfulPair):ℝ)/(H:ℝ)^2

theorem box_density_bound {ps:List ℕ} (nd:ps.Nodup) (hs:∀p∈ps,splitPrime p) {H:ℕ} (large:sieveMod ps≤H):
    powerfulDensity H*(1+reciprocalSum ps)≤4:=by
  let M:=sieveMod ps
  let k:=H/M+1
  have mp:0<M:=sieveMod_pos hs
  have cap:H≤k*M:=by
    have rem:=Nat.mod_lt H mp
    have eq:=Nat.mod_add_div H M
    dsimp [k];rw [Nat.add_mul,Nat.mul_comm (H/M),Nat.one_mul];omega
  have upper:k*M≤2*H:=by
    have div:=Nat.div_mul_le_self H M
    dsimp [k];rw [Nat.add_mul,Nat.one_mul];change M≤H at large;omega
  have actual:=census_box_bound (H:=H) (k:=k) mp cap (pass_stable ps) (fun _ _ power=>powerful_passes power hs)
  rw [sieve_count nd hs] at actual
  have A:(Nat.card (Census H powerfulPair):ℝ)≤(k:ℝ)^2*((ps.map localGood).prod:ℝ):=by exact_mod_cast actual
  have positive:0<(H:ℝ):=by exact_mod_cast mp.trans_le large
  have recNonneg:0≤reciprocalSum ps:=List.sum_nonneg (fun a ha=>by obtain ⟨q,_,rfl⟩:=List.mem_map.mp ha;positivity)
  have B:=mul_le_mul_of_nonneg_right A (show 0≤1+reciprocalSum ps by linarith)
  have C:=mul_le_mul_of_nonneg_left (sieve_decay hs) (sq_nonneg (k:ℝ))
  have U:(k:ℝ)*(M:ℝ)≤2*(H:ℝ):=by exact_mod_cast upper
  have U2:=pow_le_pow_left₀ (show 0≤(k:ℝ)*(M:ℝ) by positivity) U 2
  unfold powerfulDensity;rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos positive 2)).mpr
  change (k:ℝ)^2*(((ps.map localGood).prod:ℝ)*(1+reciprocalSum ps))≤(k:ℝ)^2*(M:ℝ)^2 at C
  nlinarith only [B,C,U2]

theorem powerful_density_zero:Tendsto powerfulDensity atTop (𝓝 0):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨ps,nd,hs,high⟩:=abundant_split_primes (4/ε)
  refine ⟨sieveMod ps,fun H large=>?_⟩
  have bound:=box_density_bound nd hs large
  have pos:0<1+reciprocalSum ps:=by have:=div_pos (by norm_num : (0:ℝ)<4) ep;linarith only [this,high]
  have strict:4<ε*(1+reciprocalSum ps):=by
    have h:=(div_lt_iff₀ ep).mp high
    linarith only [h,ep,mul_add ε 1 (reciprocalSum ps),mul_comm ε (reciprocalSum ps),mul_one ε]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤powerfulDensity H by unfold powerfulDensity;positivity)]
  exact (mul_lt_mul_iff_left₀ pos).mp (bound.trans_lt strict)

#print axioms census_box_bound
#print axioms box_density_bound
#print axioms powerful_density_zero
end PowerfulEuclid.EqualityCase

