import DeepReturnDenominators
import ReflectedOrbitReturns
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth Bisection.GlobalReturn

noncomputable def nextStep (f : ℝ→ℝ) (n j : ℕ) : ℝ :=
  let v:=Orbit.question j (2^n)
  normalizedStep f v.2 v.1
noncomputable section
theorem lower_successive {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (low : 2*j<2^n) (other : j≠1) (again_ : nextStep f n j<1) :
    11432464<n ∧ 2^5716233<forwardDen n j ∧ normalizedStep f n j<1/(2:ℝ)^5716233 := by
  have js:j<2^n:=by omega
  have right:j+1≠2^n:=by omega
  have lt:=finite_double_exclusion hf depth odd js other right again_
  have half:=two_implies_half hf depth odd js other right again_
  obtain ⟨m,e⟩ : ∃ m,n=m+1:=⟨n-1,by omega⟩
  let i:=j/2
  have idx:j=2*i+1:=by dsimp[i];omega
  have fit:i<2^m:=by rw [e,pow_succ] at js;omega
  have h:|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|<1/(2:ℝ)^(n+1):=by
    apply (lt_div_iff₀ (by positivity)).mpr
    rw [pow_succ];unfold normalizedStep at half
    linarith only [half]
  rw [e,idx] at h low
  have win:=mid_lower (half_step_local hf (show 8 ≤ m by omega) fit h) low
  rw [←idx,←e] at win
  have bound:=ten_million_forward hf odd lt win half
  obtain ⟨_,_,_,scale⟩:=all_numerator_code hf odd depth (by omega) js
  have z:=scaled_return_iff hf depth odd js 0
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,add_zero] at z
  have small:=z.mp again_
  have den_: (2:ℝ)^5716233≤forwardDen n j:=by exact_mod_cast bound.le
  have pos:0≤normalizedStep f n j:=by unfold normalizedStep;positivity
  refine ⟨lt,bound,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right den_ pos).trans_lt small

theorem global_successive {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (left : j≠1) (right : j+1≠2^n)
    (again_ : nextStep f n j<1) :
    11432464<n ∧ normalizedStep f n j<1/(2:ℝ)^5716233 := by
  obtain ⟨od,low,eq⟩:=fold_step hf depth odd js
  have fl:=folded_next_step hf depth odd js
  have again_u:nextStep f n (min j (2^n-j))<1:=by unfold nextStep;exact fl ▸ again_
  have u:=lower_successive hf depth od low (by omega) again_u
  exact ⟨u.1,eq.trans_lt u.2.2⟩

theorem orbit_forward_invariant {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (v : ℕ×ℕ) (depth : 2≤v.2) (odd : v.1%2=1) (js : v.1<2^v.2)
    (exit_ : 1≤normalizedStep f v.2 v.1) (k : ℕ) :
    let w:=(Orbit.nextDyad^[k]) v
    1≤normalizedStep f w.2 w.1 := by
  induction k generalizing v with
  | zero=>exact exit_
  | succ k ih=>
    obtain ⟨more,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
    have step:1≤nextStep f v.2 v.1:=le_of_not_gt (fun h=>not_lt_of_ge exit_ (predecessor_near hf depth odd js h))
    rw [Function.iterate_succ_apply]
    apply ih (Orbit.nextDyad v) (by change 2≤(Orbit.question v.1 (2^v.2)).2;omega) po sz step

#print axioms global_successive
#print axioms orbit_forward_invariant
end
end MinkowskiSeparation.Stern

