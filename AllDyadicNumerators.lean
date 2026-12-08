import GlobalReturnPruning
import PurePowerDisplacement
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

theorem all_numerator_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (early : 2≤n) (jp : 0<j) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    n < v.2 ∧ v.1%2=1 ∧ v.1 < 2^v.2 ∧
    normalizedStep f n j=(displacementNumerator n j:ℝ)/(2:ℝ)^(v.2-n) := by
  let v:=Orbit.question j (2^n)
  have val:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have count:=Orbit.denominator_growth hf odd js.le val
  have fib : Nat.fib (n+2)<2^n:=by
    by_cases h:6≤n
    · exact (Nat.fib_mono (show n+2≤n+2*n/5+2 by omega)).trans_lt (two_fifths_grid n h)
    · interval_cases n <;> decide
  have big:n<v.2:=by
    by_contra! small
    exact (not_lt_of_ge count) ((Nat.fib_mono (show v.2+2≤n+2 by omega)).trans_lt fib)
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

theorem all_numerator_parity {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (early : 2≤n) (jp : 0<j) (js : j<2^n) : displacementNumerator n j%2=1 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨long,po,_,_⟩:=all_numerator_code hf odd early jp js
  change n < v.2 at long
  change v.1%2=1 at po
  let t:=v.2-n-1
  have e:v.2-n=t+1:=by dsimp[t];omega
  change rankDistance v.1 (2^(v.2-n)*j)%2=1
  rw [e,pow_succ,show 2^t*2*j=2*(2^t*j) by ring]
  unfold rankDistance
  omega

theorem all_exact_displacement {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (early : 2≤n) (jp : 0<j) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/(2:ℝ)^v.2 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨long,_,_,val⟩:=all_numerator_code hf odd early jp js
  change n < v.2 at long
  let t:=v.2-n
  have e:v.2=n+t:=by dsimp[t];omega
  change (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/(2:ℝ)^t at val
  change _=(displacementNumerator n j:ℝ)/(2:ℝ)^v.2
  rw [e,pow_add]
  apply (eq_div_iff (by positivity : (2:ℝ)^n*2^t≠0)).mpr
  have v':= (eq_div_iff (by positivity : (2:ℝ)^t≠0)).mp val
  linarith only [v']


theorem equal_odd_significands {a b s t : ℕ} (oa : a%2=1) (ob : b%2=1)
    (eq : (a:ℝ)/2^s=(b:ℝ)/2^t) : a=b := by
  have cross:a*2^t=b*2^s:=by
    exact_mod_cast (div_eq_div_iff (by positivity : (2:ℝ)^s≠0) (by positivity : (2:ℝ)^t≠0)).mp eq
  have ca : a.Coprime (2^s):=(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr oa)).pow_right _
  have cb : b.Coprime (2^t):=(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ob)).pow_right _
  apply Nat.dvd_antisymm
  · apply ca.dvd_of_dvd_mul_right
    rw [←cross]
    exact dvd_mul_right _ _
  · apply cb.dvd_of_dvd_mul_right
    rw [cross]
    exact dvd_mul_right _ _

theorem small_half_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (late : 6≤n) (odd : j%2=1) (jp : 0<j) (js : j<2^n)
    (small : displacementNumerator n j≤2^(2*n/5)) :
    |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|<1/(2:ℝ)^(n+1) := by
  let v:=Orbit.question j (2^n)
  let D:=displacementNumerator n j
  let k:=2*n/5
  have val:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have count:=Orbit.denominator_growth hf odd js.le val
  have big:n+k<v.2:=by
    by_contra! low
    exact (not_lt_of_ge count) ((Nat.fib_mono (show v.2+2≤n+2*n/5+2 by dsimp[k] at low;omega)).trans_lt (two_fifths_grid n late))
  have od:D%2=1:=all_numerator_parity hf odd (by omega) jp js
  have kp:0<k:=by dsimp[k];omega
  have even:(2:ℕ)^k%2=0:=by
    obtain ⟨l,hl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kp)
    rw [hl,pow_succ];omega
  have strict:D<2^k:=by change D≤2^k at small;omega
  have factor:2*D<2^(v.2-n):=calc
    2*D < 2^k*2 :=by omega
    _ = 2^(k+1) :=(pow_succ _ _).symm
    _ ≤ 2^(v.2-n) :=Nat.pow_le_pow_right (by decide) (by omega)
  have eq:=all_exact_displacement hf odd (by omega) jp js
  change _=(D:ℝ)/2^v.2 at eq
  rw [eq]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have e:v.2=n+(v.2-n):=by omega
  rw [pow_succ (2:ℝ) n,one_mul,show (2:ℝ)^v.2=2^n*2^(v.2-n) by nth_rw 1 [e];exact pow_add _ _ _]
  have h:(2:ℝ)*D<2^(v.2-n):=by exact_mod_cast factor
  linarith only [mul_lt_mul_of_pos_left h (by positivity : 0<(2:ℝ)^n)]
end MinkowskiSeparation.Stern

