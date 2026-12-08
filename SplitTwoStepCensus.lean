import SplitWeightBudget
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 MinkowskiSeparation.Stern MinkowskiSeparation.CenterGrowth

theorem candidate_small_step {n i:ℕ} (cand:splitCandidate n i) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    normalizedStep f (n+1) (2*i+1)<1:=by
  obtain ⟨fit,_,_,l,r,_⟩:=cand
  have u:0<leftWeight n i:=by
    unfold leftWeight
    rw [pow_succ]
    change (2*2^n)*(vertex n i).1<(2*i+1)*(vertex n i).2 at l
    change (2*i+1)*(vertex n (i+1)).2<(2*2^n)*(vertex n (i+1)).1 at r
    apply sub_pos.mpr
    rw [mul_comm ((2:ℤ)^n) 2]
    exact_mod_cast r
  have v:0<rightWeight n i:=by
    unfold rightWeight
    rw [pow_succ,mul_comm ((2:ℤ)^n) 2]
    apply sub_pos.mpr
    exact_mod_cast l
  have close:|f (((2*i+1:ℕ):ℝ)/2^(n+1))-(((2*i+1:ℕ):ℝ)/2^(n+1))|<1/(2:ℝ)^(n+1):=by
    apply (balanced_step hf fit 0).mpr
    simpa using And.intro v u
  exact (show _ < _ by simpa only [normalizedStep,mul_comm] using (lt_div_iff₀ (by positivity)).mp close)

private theorem seed_open {n j:ℕ} (x:((j:ℝ)/2^n)∈Icc (5/12:ℝ) (3/7)):((j:ℝ)/2^n)∈Ioo (5/12:ℝ) (3/7):=by
  have pos:0<(2:ℝ)^n:=by positivity
  refine ⟨lt_of_le_of_ne x.1 ?_,lt_of_le_of_ne x.2 ?_⟩
  · intro e
    have h:5*2^n=j*12:=by exact_mod_cast (div_eq_div_iff (by norm_num : (12:ℝ)≠0) pos.ne').mp e
    have d:3∣5*2^n:=⟨j*4,by omega⟩
    have no:¬(3∣2^n):=fun h=> (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    rcases Nat.prime_three.dvd_mul.mp d with z|z
    · exact (by decide : ¬3∣5) z
    · exact no z
  · intro e
    have h:j*7=3*2^n:=by exact_mod_cast (div_eq_div_iff pos.ne' (by norm_num : (7:ℝ)≠0)).mp e
    have d:7∣3*2^n:=⟨j,by omega⟩
    have prime:Nat.Prime 7:=by decide
    rcases prime.dvd_mul.mp d with z|z
    · exact (by decide : ¬7∣3) z
    · exact (by decide : ¬7∣2) (prime.dvd_of_dvd_pow z)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem two_step_escape {n i:ℕ} (cand:splitCandidate n i) (early:n+1≤11432464)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):survives (mesh n i) 2 (2*i+1) (2^(n+1))=false:=by
  by_contra! no
  have yes:survives (mesh n i) 2 (2*i+1) (2^(n+1))=true:=by cases e:survives (mesh n i) 2 (2*i+1) (2^(n+1)) <;> simp_all
  have band:= (survives_iff cand.1 hf 2 _ _ (Nat.two_pow_pos _) |>.mp yes) 0 (by omega)
  change ((2*i+1:ℕ):ℝ)/(2^(n+1):ℕ)∈splitBand n i at band
  simp only [Nat.cast_pow,Nat.cast_ofNat] at band
  have win:=seed_open ⟨(le_max_left ..).trans band.1,band.2.trans (min_le_left ..)⟩
  have listed:=(mesh_step_census hf (j:=2*i+1) (by omega) early win).1.mp (candidate_small_step cand hf)
  simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
  rcases listed with h|h|h|h|h
  all_goals obtain ⟨a,b⟩:=h
  · obtain ⟨rfl,rfl⟩:n=5 ∧ i=13:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=9 ∧ i=215:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=10 ∧ i=430:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=14 ∧ i=6887:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=16 ∧ i=27549:=by omega
    exact no (by decide +kernel)
#print axioms candidate_small_step
#print axioms two_step_escape
end MinkowskiSeparation.MixedGrowth.LocalSplit
