import PrimitiveQuarticDensity
namespace PowerfulEuclid.EqualityCase
open Finset Filter Set
open scoped Topology
noncomputable def pairFraction (P:ℕ→ℕ→Prop) (H:ℕ):ℝ:=(Nat.card (Census H P):ℝ)/(H:ℝ)^2

theorem pass_box_bound {ps:List ℕ} (nd:ps.Nodup) (hs:∀p∈ps,splitPrime p) {H:ℕ} (large:sieveMod ps≤H):
    pairFraction (sievePass ps) H*(1+reciprocalSum ps)≤4:=by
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
  have actual:=census_box_bound (H:=H) (k:=k) mp cap (pass_stable ps) (fun _ _ pass=>pass)
  rw [sieve_count nd hs] at actual
  have A:(Nat.card (Census H (sievePass ps)):ℝ)≤(k:ℝ)^2*((ps.map localGood).prod:ℝ):=by exact_mod_cast actual
  have positive:0<(H:ℝ):=by exact_mod_cast mp.trans_le large
  have recNonneg:0≤reciprocalSum ps:=List.sum_nonneg (fun a ha=>by obtain ⟨q,_,rfl⟩:=List.mem_map.mp ha;positivity)
  have B:=mul_le_mul_of_nonneg_right A (show 0≤1+reciprocalSum ps by linarith)
  have C:=mul_le_mul_of_nonneg_left (sieve_decay hs) (sq_nonneg (k:ℝ))
  have U:(k:ℝ)*(M:ℝ)≤2*(H:ℝ):=by exact_mod_cast upper
  have U2:=pow_le_pow_left₀ (show 0≤(k:ℝ)*(M:ℝ) by positivity) U 2
  unfold pairFraction;rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos positive 2)).mpr
  change (k:ℝ)^2*(((ps.map localGood).prod:ℝ)*(1+reciprocalSum ps))≤(k:ℝ)^2*(M:ℝ)^2 at C
  nlinarith only [B,C,U2]

theorem abundant_above (lo:ℕ) (B:ℝ):∃ps:List ℕ,ps.Nodup ∧ (∀p∈ps,lo<p ∧ splitPrime p) ∧ B<reciprocalSum ps:=by
  let g:=fun n:ℕ=>if lo<n ∧ splitPrime n then (1:ℝ)/n else 0
  have eq:g=ᶠ[cofinite] reciprocalTerm:=by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop lo] with n h
    simp [g,reciprocalTerm,h]
  have nons:¬Summable g:=fun h=>split_reciprocals_diverge ((summable_congr_cofinite eq).mp h)
  have nn:∀n,0≤g n:=fun n=>by dsimp[g];split <;> positivity
  obtain ⟨N,high⟩:∃N:ℕ,B<∑n∈range N,g n:=by
    by_contra! bound
    exact nons (summable_of_sum_range_le nn bound)
  let s:Finset ℕ:=(range N).filter (fun n=>lo<n ∧ splitPrime n)
  refine ⟨s.toList,s.nodup_toList,fun p hp=>(mem_filter.mp (mem_toList.mp hp)).2,?_⟩
  rw [reciprocalSum,Finset.sum_map_toList]
  simpa [s,Finset.sum_filter,g] using high

theorem fraction_cover {P Q R:ℕ→ℕ→Prop} (H:ℕ) (cover:∀x y,P x y→Q x y ∨ R x y):
    pairFraction P H≤pairFraction Q H+pairFraction R H:=by
  classical
  let tag (u:Census H P):Census H Q ⊕ Census H R:=
    if h:Q u.val.1.val u.val.2.val then Sum.inl ⟨u.val,h⟩ else Sum.inr ⟨u.val,(cover _ _ u.property).resolve_left h⟩
  let forget:Census H Q ⊕ Census H R→Fin H × Fin H:=Sum.elim Subtype.val Subtype.val
  have forgets (u:Census H P):forget (tag u)=u.val:=by unfold tag;split <;> rfl
  have inj:Function.Injective tag:=fun a b eq=>Subtype.ext ((forgets a).symm.trans ((congrArg forget eq).trans (forgets b)))
  have cards:=Nat.card_le_card_of_injective tag inj
  rw [Nat.card_sum] at cards
  unfold pairFraction
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast cards) (sq_nonneg _)

#print axioms pass_box_bound
#print axioms abundant_above
#print axioms fraction_cover
end PowerfulEuclid.EqualityCase
