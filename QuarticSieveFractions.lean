import PowerfulQuarticSieve
namespace PowerfulEuclid.EqualityCase
open Finset Filter Set
noncomputable def reciprocalSum (ps:List ℕ):ℝ:=(ps.map (fun p:ℕ=>(1:ℝ)/p)).sum

theorem local_good_decay {p:ℕ} (hp:splitPrime p):
    (localGood p:ℝ)*(1+1/(p:ℝ)) ≤ (p:ℝ)^4:=by
  have split:p%8=1:=(ZMod.natCast_eq_natCast_iff' p 1 8).mp (by simpa using hp.2)
  have prime:=hp.1.two_le
  have big:4≤p:=by omega
  have sq:(p-1)^2≤p^2:=Nat.pow_le_pow_left (by omega) _
  have inside:4*p*(p-1)^2≤p^4:=calc
    _ ≤ p*p*p^2:=Nat.mul_le_mul (Nat.mul_le_mul_right _ big) sq
    _ = _:=by ring
  have pos:0<(p:ℝ):=by exact_mod_cast hp.1.pos
  have two:(2:ℝ)≤p:=by exact_mod_cast prime
  have save:(p:ℝ)^2 ≤ (2*((p:ℝ)-1))^2:=pow_le_pow_left₀ pos.le (by linarith only [two]) 2
  have dec:4*(p:ℝ)*((p:ℝ)-1)^2 ≥ (p:ℝ)^3:=by nlinarith only [mul_le_mul_of_nonneg_left save pos.le]
  unfold localGood
  push_cast [Nat.cast_sub inside,Nat.cast_sub hp.1.pos]
  rw [show (1:ℝ)+1/p=((p:ℝ)+1)/p by field_simp]
  rw [←mul_div_assoc]
  apply (div_le_iff₀ pos).mpr
  nlinarith only [mul_le_mul_of_nonneg_right dec (show 0≤(p:ℝ)+1 by positivity),pow_nonneg pos.le 3]

theorem sieve_decay {ps:List ℕ} (h:∀p∈ps,splitPrime p):
    ((ps.map localGood).prod:ℝ)*(1+reciprocalSum ps)≤(sieveMod ps:ℝ)^2:=by
  induction ps with
  | nil=>norm_num [reciprocalSum,sieveMod]
  | cons p ps ih=>
    have hp:=h _ List.mem_cons_self
    have tail:∀q∈ps,splitPrime q:=fun q hq=>h _ (List.mem_cons_of_mem _ hq)
    have nonneg:0≤reciprocalSum ps:=List.sum_nonneg (fun a ha=>by obtain ⟨q,_,rfl⟩:=List.mem_map.mp ha;positivity)
    have prod:=mul_le_mul (local_good_decay hp) (ih tail) (mul_nonneg (by positivity) (by linarith)) (by positivity)
    simp only [sieveMod,Nat.cast_mul,Nat.cast_pow,List.map_cons,List.prod_cons,reciprocalSum,List.sum_cons]
    change (localGood p:ℝ)*((ps.map localGood).prod:ℝ)*(1+(1/(p:ℝ)+reciprocalSum ps))≤((p:ℝ)^2*(sieveMod ps:ℝ))^2
    calc
      _ ≤ ((localGood p:ℝ)*(1+1/(p:ℝ)))*(((ps.map localGood).prod:ℝ)*(1+reciprocalSum ps)):=by
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (show 0≤(localGood p:ℝ) by positivity) (show 0≤((ps.map localGood).prod:ℝ) by positivity)) (show 0≤1/(p:ℝ) by positivity)) nonneg]
      _ ≤ _:=prod.trans_eq (by ring)

theorem abundant_split_primes (B:ℝ):∃ ps:List ℕ,ps.Nodup ∧ (∀p∈ps,splitPrime p) ∧ B<reciprocalSum ps:=by
  have nn:∀ n,0≤reciprocalTerm n:=fun n=>by unfold reciprocalTerm;split <;> positivity
  obtain ⟨N,high⟩:∃ N:ℕ,B<∑n∈range N,reciprocalTerm n:=by
    by_contra! bound
    exact split_reciprocals_diverge (summable_of_sum_range_le nn bound)
  let s:Finset ℕ:=(range N).filter splitPrime
  refine ⟨s.toList,s.nodup_toList,fun p hp=>(mem_filter.mp (mem_toList.mp hp)).2,?_⟩
  have eq:reciprocalSum s.toList=∑ n∈range N,reciprocalTerm n:=by
    unfold reciprocalSum
    rw [Finset.sum_map_toList]
    simp [s,Finset.sum_filter,reciprocalTerm]
  rwa [eq]

#print axioms sieve_decay
#print axioms abundant_split_primes
end PowerfulEuclid.EqualityCase

