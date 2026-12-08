import QuarticPeriodMoments
namespace PowerfulEuclid.EqualityCase
open Finset

theorem variance_le_mean (s:List ℕ):primeVariance s≤primeMean s:=by
  induction s with
  | nil=>rfl
  | cons p ps ih=>
    change hitRate p*(1-hitRate p)+primeVariance ps≤hitRate p+primeMean ps
    nlinarith only [sq_nonneg (hitRate p),ih]

theorem period_lower_tail (s:List ℕ) (nd:s.Nodup) (hs:∀p∈s,splitPrime p) (pos:0<primeMean s):
    let M:=sieveMod s;let X:=fun z:Fin M × Fin M=>(hitSum s z.1.val z.2.val:ℚ)
    let small:=Finset.univ.filter (fun z=>X z≤primeMean s/2)
    (small.card:ℚ)/(M:ℚ)^2≤4/primeMean s:=by
  classical
  intro M X small
  let u:=primeMean s
  have mp:(0:ℚ)<M:=by exact_mod_cast sieveMod_pos hs
  have m2:0<(M:ℚ)^2:=sq_pos_of_pos mp
  have each (z) (hz:z∈small):u^2/4≤(X z-u)^2:=by
    have h:X z≤u/2:=(Finset.mem_filter.mp hz).2
    have abs_:=pow_le_pow_left₀ (show 0≤u/2 by dsimp[u];positivity) (show u/2≤u-X z by linarith) 2
    nlinarith only [abs_]
  have summed:=Finset.sum_le_sum each
  have all_:(∑z∈small,(X z-u)^2)≤∑z,(X z-u)^2:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  simp only [Finset.sum_const,nsmul_eq_mul] at summed
  have V: (∑z,(X z-u)^2)=(M:ℚ)^2*primeVariance s:=by
    have eq:=(div_eq_iff m2.ne').mp (period_moments s nd hs).2
    exact eq.trans (mul_comm ..)
  rw [V] at all_
  have upper:=all_.trans (mul_le_mul_of_nonneg_left (variance_le_mean s) m2.le)
  apply (div_le_div_iff₀ m2 pos).mpr
  apply (mul_le_mul_iff_left₀ pos).mp
  change _≤_
  nlinarith only [summed.trans upper]

theorem arbitrarily_large_means (lo:ℕ) (B:ℝ):
    ∃s:List ℕ,s.Nodup ∧ (∀p∈s,lo<p ∧ splitPrime p) ∧ B<(primeMean s:ℝ):=by
  obtain ⟨s,nd,primes,large⟩:=abundant_above lo B
  refine ⟨s,nd,primes,large.trans_le ?_⟩
  have local_ (p:ℕ) (hp:splitPrime p):1/(p:ℝ)≤(hitRate p:ℝ):=by
    have pn:=hp.1.two_le
    have two:(2:ℝ)≤p:=by exact_mod_cast pn
    have pos:(0:ℝ)<p:=by linarith
    unfold hitRate hitMass
    push_cast [Nat.cast_sub hp.1.pos]
    apply (div_le_div_iff₀ pos (pow_pos pos _)).mpr
    have sq:=pow_le_pow_left₀ pos.le (show (p:ℝ)≤2*((p:ℝ)-1) by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg (p:ℝ))]
  clear large nd
  induction s with
  | nil=>simp [primeMean,reciprocalSum]
  | cons p ps ih=>
    have rest:=ih (fun q h=>primes q (List.mem_cons_of_mem _ h))
    change 1/(p:ℝ)+reciprocalSum ps≤((hitRate p+primeMean ps:ℚ):ℝ)
    push_cast
    exact add_le_add (local_ _ (primes _ List.mem_cons_self).2) rest

#print axioms period_lower_tail
#print axioms arbitrarily_large_means
end PowerfulEuclid.EqualityCase

