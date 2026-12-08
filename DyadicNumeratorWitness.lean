import DyadicNumeratorGap
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

theorem residual_of_small_numerator {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j k : ℕ}
    (jp : 0<j) (js : j < 2^n) (odd : j%2=1) (fit : n+k ≤ (Orbit.question j (2^n)).2)
    (small : displacementNumerator n j ≤ 2^k) :
    |(j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1| ≤ Nat.fib (k+2) := by
  let v:=Orbit.question j (2^n)
  let h:=v.2-n-k
  have sum:n+h+k=v.2:=by change n+k≤v.2 at fit;dsimp[h];omega
  let B:=2^k*(2^h*j)
  have repr:2^(v.2-n)*j=B:=by
    have e:v.2-n=k+h:=by omega
    rw [e,pow_add];dsimp[B];ring
  change rankDistance v.1 (2^(v.2-n)*j) ≤ 2^k at small
  rw [repr] at small
  unfold rankDistance at small
  have d:=near_rank_determinant n j h k v.1 jp js (by change B≤v.1+2^k;omega) (by change v.1≤B+2^k;omega)
  rw [sum] at d
  have ev:=Orbit.proper_code jp js
  have hyp:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have yval : f ((j:ℝ)/(2^n:ℕ))=(v.1:ℝ)/2^v.2:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hyp
  have vertexEq:=exact_preimage_vertex hf (Nat.two_pow_pos n) js.le
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left n) ev.2.2 yval
  change vertex v.2 v.1=(j,2^n) at vertexEq
  rw [vertexEq] at d
  unfold det at d
  push_cast at d
  simpa only [mul_comm (j:ℤ),mul_comm ((2:ℤ)^n)] using d

theorem numerator_fan_by_budget {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i k : ℕ}
    (win : ((2*i+1:ℕ):ℝ)/2^(n+1)∈Ioo (5/12:ℝ) (3/7)) (budget : (2*(n+1)+4)*Nat.fib ((n+1)+k+3)<2^(n+1))
    (small : displacementNumerator (n+1) (2*i+1) ≤ 2^k) :
    dyadicFanTest (n+1) (2*i) := by
  let N:=n+1
  let J:=2*i+1
  have odd:J%2=1:=by dsimp[J];omega
  obtain ⟨jp,js,lo,hi,_⟩:=seed_data win
  have fit:i<2^n:=by rw [pow_succ] at js;omega
  let v:=Orbit.question J (2^N)
  have val:=dyadic_image_code hf N J v.2 v.1 js.le rfl
  have size:=Orbit.denominator_growth hf odd js.le val
  have more:N+k<v.2:=by
    by_contra! low
    have a:=Nat.fib_mono (show v.2+2≤N+k+3 by omega)
    have b:Nat.fib (N+k+3)≤(2*N+4)*Nat.fib (N+k+3):=Nat.le_mul_of_pos_left _ (by omega)
    exact (not_lt_of_ge size) ((a.trans b).trans_lt budget)
  have res:=residual_of_small_numerator hf jp js odd more.le small
  let q:=(vertex N J).2
  let E:=fanResidual N (2*i)
  change |(J:ℤ)*(q:ℤ)-(2:ℤ)^N*(vertex N J).1| ≤ (Nat.fib (k+2):ℤ) at res
  have e:E=(J:ℤ)*q-(2:ℤ)^N*(vertex N J).1:=rfl
  rw [←e] at res
  have upper:q≤Nat.fib (N+2):=(Orbit.fib_mesh N J).1
  have gap:(2*N+4)*q*Nat.fib (k+2)<2^N:=by
    calc _ ≤ (2*N+4)*(Nat.fib (N+2)*Nat.fib (k+2)):=by
              rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
         _ ≤ (2*N+4)*Nat.fib (N+k+3):=Nat.mul_le_mul_left _ (fib_product N k)
         _ < _ :=budget
  apply small_residual_suffices fit ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right _) lo hi
  change (2*(N:ℤ)+4)*q*|E| < (2:ℤ)^N
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left res (by positivity))
  exact_mod_cast gap

theorem small_numerator_fan {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (win : ((2*i+1:ℕ):ℝ)/2^(n+1)∈Ioo (5/12:ℝ) (3/7)) (late : 371≤n+1)
    (small : displacementNumerator (n+1) (2*i+1) ≤ 2^(2*(n+1)/5)) :
    dyadicFanTest (n+1) (2*i) :=
  numerator_fan_by_budget hf win (two_fifths_budget (n+1) late) small

theorem small_numerator_forces_nine {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) (new_ : (n,j)≠(6,27))
    (small : displacementNumerator n j ≤ 2^(2*n/5)) :
    11432464 < n ∧ (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ∧
      ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z := by
  have late:11432464<n:=by
    by_contra! early
    exact new_ ((finite_numerator_exception hf odd win early).mp small)
  refine ⟨late,?_⟩
  obtain ⟨m,eq⟩ : ∃ m,n=m+1:=⟨n-1,by omega⟩
  let i:=j/2
  have index:j=2*i+1:=by dsimp[i];omega
  rw [eq,index] at win small
  have fan:=small_numerator_fan hf win (by omega) small
  exact ⟨(exceptional_iff_fan hf).mpr ⟨m+1,2*i,fan⟩,nine_of_dyadic_fan hf fan⟩

#print axioms residual_of_small_numerator
#print axioms small_numerator_forces_nine
end MinkowskiSeparation.Stern

