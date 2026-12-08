import NearRankDeterminant
import FibonacciNumeratorBudget
import QuadraticBirthWitness
import SharpDyadicEscape
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

def rankDistance (p q : ℕ) : ℕ:=(p-q)+(q-p)

def displacementNumerator (n j : ℕ) : ℕ:=
  let v:=Orbit.question j (2^n)
  rankDistance v.1 (2^(v.2-n)*j)

theorem seed_data {n j : ℕ} (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    0 < j ∧ j < 2^n ∧ 5*2^n < 12*j ∧ 7*j < 3*2^n ∧ 6 ≤ n := by
  have mp:0 < (2:ℝ)^n:=by positivity
  have lo:5*2^n < 12*j:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) mp).mp win.1] : (5:ℝ)*2^n < 12*j)
  have hi:7*j < 3*2^n:=by rw [Nat.mul_comm 7];exact_mod_cast (div_lt_div_iff₀ mp (by norm_num : (0:ℝ)<7)).mp win.2
  have fit:j < 2^n:=by exact_mod_cast (div_lt_one mp).mp (win.2.trans (by norm_num))
  refine ⟨by omega,fit,lo,hi,?_⟩
  by_contra! h
  interval_cases n <;> norm_num at lo hi <;> omega

theorem numerator_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    let v:=Orbit.question j (2^n)
    n+2*n/5 < v.2 ∧ v.1%2=1 ∧ v.1 < 2^v.2 ∧
    normalizedStep f n j=(displacementNumerator n j:ℝ)/(2:ℝ)^(v.2-n) := by
  obtain ⟨jp,js,_,_,late⟩:=seed_data win
  let v:=Orbit.question j (2^n)
  have val:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have count:=Orbit.denominator_growth hf odd js.le val
  have big:n+2*n/5 < v.2:=by
    by_contra! small
    exact (not_lt_of_ge count) ((Nat.fib_mono (show v.2+2≤n+2*n/5+2 by omega)).trans_lt (two_fifths_grid n late))
  have proper:=Orbit.proper_code jp js
  refine ⟨big,proper.1,proper.2.2,?_⟩
  let t:=v.2-n
  have sum:v.2=n+t:=by dsimp[t];omega
  have Mp:0 < (2:ℝ)^n:=by positivity
  have Tp:0 < (2:ℝ)^t:=by positivity
  change (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(rankDistance v.1 (2^t*j):ℝ)/2^t
  rw [val,sum,pow_add]
  have id:(2:ℝ)^n*((v.1:ℝ)/(2^n*2^t)-j/2^n)=((v.1:ℝ)-(2^t*j))/2^t:=by field_simp
  nth_rw 1 [←abs_of_pos Mp]
  rw [←abs_mul,id,abs_div,abs_of_pos Tp]
  congr 1
  unfold rankDistance
  by_cases h:2^t*j ≤ v.1
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg]
    · push_cast;rfl
    · exact sub_nonneg.mpr (by exact_mod_cast h)
  · have h':v.1 ≤ 2^t*j:=by omega
    rw [Nat.sub_eq_zero_of_le h',Nat.zero_add,Nat.cast_sub h',abs_of_nonpos]
    · push_cast;ring
    · exact sub_nonpos.mpr (by exact_mod_cast h')

theorem small_numerator_near {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7))
    (small : displacementNumerator n j ≤ 2^(2*n/5)) : normalizedStep f n j < 1 := by
  obtain ⟨large,_,_,val⟩:=numerator_code hf odd win
  rw [val]
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast small.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem finite_numerator_exception {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) (early : n ≤ 11432464) :
    displacementNumerator n j ≤ 2^(2*n/5) ↔ (n,j)=(6,27) := by
  constructor
  · intro small
    have listed:=(mesh_step_census hf odd early win).1.mp (small_numerator_near hf odd win small)
    simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
    rcases listed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    all_goals exfalso;revert small;decide +kernel
  · rintro h;cases h;decide +kernel

#print axioms numerator_code
#print axioms finite_numerator_exception
end MinkowskiSeparation.Stern

