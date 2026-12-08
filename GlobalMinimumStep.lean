import GlobalReturnCensus
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection.GlobalReturn CenterGrowth

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem coarse_half_returns : ∀ n:Fin 9,∀ j:Fin (2^n.val), 2≤n.val → j.val%2=1 → 2*j.val<2^n.val →
    (2*displacementNumerator n j<2^((Orbit.question j (2^n.val)).2-n.val) ↔
      (n.val,j.val)=(4,7) ∨ (n.val,j.val)=(6,27)) := by decide +kernel

theorem step7 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : normalizedStep f 4 7=1/4 := by
  have eq:=dyadic_image_code hf 4 7 6 29 (by decide) (by decide +kernel)
  unfold normalizedStep;rw [eq];norm_num

theorem lower_half_returns {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n)
    (odd : j%2=1) (cap : n≤11432464) (low : 2*j<2^n) :
    normalizedStep f n j<1/2 ↔ (n,j)=(4,7) ∨ (n,j)=(6,27) := by
  have js:j<2^n:=by omega
  by_cases early:n≤8
  · obtain ⟨_,_,_,val⟩:=all_numerator_code hf odd depth (by omega) js
    rw [val,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast coarse_half_returns ⟨n,by omega⟩ ⟨j,js⟩ depth odd low
  constructor
  · intro half
    obtain ⟨m,enm⟩ : ∃ m,n=m+1:=⟨n-1,by omega⟩
    let i:=j/2
    have idx:j=2*i+1:=by dsimp[i];omega
    have fit:i<2^m:=by rw [enm,pow_succ] at js;omega
    have near_:|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|<1/(2:ℝ)^(n+1):=by
      apply (lt_div_iff₀ (by positivity)).mpr
      rw [pow_succ]
      unfold normalizedStep at half
      linarith only [half]
    rw [enm,idx] at near_ low
    have win:=mid_lower (half_step_local hf (show 8 ≤ m by omega) fit near_) low
    rw [←idx,←enm] at win
    have listed:=(mesh_step_census hf odd cap win).1.mp (half.trans (by norm_num))
    simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
    rcases listed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr rfl
    · rw [step431 hf] at half;norm_num at half
    · rw [step861 hf] at half;norm_num at half
    · rw [step13775 hf] at half;norm_num at half
    · rw [step55099 hf] at half;norm_num at half
  · rintro (h|h) <;> cases h
    · rw [step7 hf];norm_num
    · rw [step27 hf];norm_num

theorem global_minima {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n)
    (odd : j%2=1) (cap : n≤11432464) (fit : j<2^n) :
    (normalizedStep f n j<1/2 ↔ foldedRank n j=(4,7) ∨ foldedRank n j=(6,27)) ∧
    1/8≤normalizedStep f n j ∧ (normalizedStep f n j=1/8 ↔ foldedRank n j=(6,27)) := by
  obtain ⟨od,low,eq⟩:=fold_step hf depth odd fit
  let u:=min j (2^n-j)
  change normalizedStep f n j=normalizedStep f n u at eq
  have half:=lower_half_returns hf depth od cap low
  change normalizedStep f n u<1/2 ↔ (n,u)=(4,7) ∨ (n,u)=(6,27) at half
  rw [eq]
  refine ⟨half,?_⟩
  have val (a b:ℕ) (h:(n,u)=(a,b)):normalizedStep f n u=normalizedStep f a b:=congrArg (fun p:ℕ×ℕ=>normalizedStep f p.1 p.2) h
  by_cases h:normalizedStep f n u<1/2
  · rcases half.mp h with a|a
    · rw [val 4 7 a,step7 hf]
      change 1/8≤(1:ℝ)/4 ∧ (1/4=(1:ℝ)/8 ↔ (n,u)=(6,27))
      rw [a];norm_num
    · rw [val 6 27 a,step27 hf]
      change 1/8≤(1:ℝ)/8 ∧ (1/8=(1:ℝ)/8 ↔ (n,u)=(6,27))
      rw [a];norm_num
  · have b:1/2≤normalizedStep f n u:=le_of_not_gt h
    refine ⟨by linarith,⟨fun h=>by linarith,fun a=>False.elim (h (half.mpr (Or.inr a)))⟩⟩

#print axioms global_minima
end MinkowskiSeparation.Stern

