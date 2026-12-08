import DyadicParentDenominators
import HalfLocal
open private OMA.P_oeis_a048820_R1_H2.iter_left from HalfLocal
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

theorem code_unique {p P m N : ℕ} (op : p%2=1) (oP : P%2=1)
    (eq : (p:ℝ)/2^m=(P:ℝ)/2^N) : p=P ∧ m=N := by
  have same:=equal_odd_significands op oP eq
  refine ⟨same,?_⟩
  subst P
  have pp:0<(p:ℝ):=by exact_mod_cast (show 0<p by omega)
  have cross:=(div_eq_div_iff (by positivity : (2:ℝ)^m≠0) (by positivity : (2:ℝ)^N≠0)).mp eq
  have powers:(2:ℝ)^N=2^m:=mul_left_cancel₀ pp.ne' cross
  exact (Nat.pow_right_injective (by decide : 2≤2) (by exact_mod_cast powers)).symm

theorem reflect_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n) (odd : j%2=1)
    (js : j<2^n) : let v:=Orbit.question j (2^n)
    Orbit.question (2^n-j) (2^n)=(2^v.2-v.1,v.2) := by
  let v:=Orbit.question j (2^n)
  let u:=2^n-j
  let w:=Orbit.question u (2^n)
  have ufit:u<2^n:=by dsimp[u];omega
  have even (k:ℕ) (kp:0<k):(2^k:ℕ)%2=0:=by
    rw [show k=(k-1)+1 by omega,pow_succ];omega
  have en:=even n (by omega)
  have ou:u%2=1:=by dsimp[u];omega
  obtain ⟨big,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at big;change v.1%2=1 at po;change v.1<2^v.2 at sz
  obtain ⟨_,ow,_,_⟩:=all_numerator_code hf ou depth (by omega) ufit
  change w.1%2=1 at ow
  have eN:=even v.2 (by omega)
  have o: (2^v.2-v.1)%2=1:=by omega
  have value:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have other:=dyadic_image_code hf n u w.2 w.1 ufit.le rfl
  have unit:(j:ℝ)/2^n∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast js.le)⟩
  have flip:=hf.2.2.2.1 _ unit
  have dyad (N J:ℕ) (ok:J≤2^N):((2^N-J:ℕ):ℝ)/2^N=1-(J:ℝ)/2^N:=by
    rw [Nat.cast_sub ok];push_cast;field_simp
  have id:(w.1:ℝ)/2^w.2=((2^v.2-v.1:ℕ):ℝ)/2^v.2:=by
    rw [←other,dyad v.2 v.1 sz.le,←value]
    change f (((2^n-j:ℕ):ℝ)/2^n)=_
    rw [dyad n j js.le,flip]
  obtain ⟨r,s⟩:=code_unique ow o id
  exact Prod.ext r s

theorem folded_next_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n) (odd : j%2=1)
    (js : j<2^n) : let v:=Orbit.question j (2^n);let w:=Orbit.question (min j (2^n-j)) (2^n)
    normalizedStep f v.2 v.1=normalizedStep f w.2 w.1 := by
  dsimp only
  rcases le_total j (2^n-j) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,reflect_code hf depth odd js]
    obtain ⟨_,_,fit,_⟩:=all_numerator_code hf odd depth (by omega) js
    unfold normalizedStep
    rw [mirrored_displacement hf fit.le]

theorem endpoint_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n : ℕ} (depth : 2≤n) :
    Orbit.question 1 (2^n)=(1,2^n-1) := by
  let v:=Orbit.question 1 (2^n)
  have more:1<(2:ℕ)^n:=one_lt_pow₀ (by decide) (by omega)
  have val:=dyadic_image_code hf n 1 v.2 v.1 more.le rfl
  have p:=OMA.P_oeis_a048820_R1_H2.iter_left hf 1 (by norm_num) (2^n-1)
  have den_:1+((2^n-1:ℕ):ℝ)=(2:ℝ)^n:=by rw [Nat.cast_sub more.le];push_cast;ring
  rw [den_,div_one,hf.2.2.1] at p
  obtain ⟨_,po,_,_⟩:=all_numerator_code hf (j:=1) (by decide) depth (by decide) more
  change v.1%2=1 at po
  simp only [Nat.cast_one] at val
  obtain ⟨a,b⟩:=code_unique po (show 1%2=1 by decide) (by simpa only [Nat.cast_one] using val.symm.trans p)
  exact Prod.ext a b

theorem endpoint_near {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n : ℕ} (depth : 2≤n) :
    normalizedStep f n 1<1 := by
  have more:1<(2:ℕ)^n:=one_lt_pow₀ (by decide) (by omega)
  have q:=endpoint_code hf depth
  have img:=dyadic_image_code hf n 1 (2^n-1) 1 more.le q
  obtain ⟨long,_,_,_⟩:=all_numerator_code hf (j:=1) (by decide) depth (by decide) more
  rw [q] at long
  change n<2^n-1 at long
  have sep:(2:ℝ)^n<2^(2^n-1:ℕ):=pow_lt_pow_right₀ (by norm_num) long
  simp only [Nat.cast_one] at img
  unfold normalizedStep
  simp only [Nat.cast_one,img]
  rw [abs_of_neg (sub_neg.mpr (one_div_lt_one_div_of_lt (by positivity) sep)),neg_sub,mul_sub]
  have cancel:(2:ℝ)^n*(1/2^n)=1:=by field_simp
  rw [cancel];have p:0<(2:ℝ)^n*(1/2^(2^n-1:ℕ)):=by positivity
  linarith

theorem endpoints_iff_second_near {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (cap : n≤11432464) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1 ↔ j=1 ∨ j+1=2^n := by
  constructor
  · intro near_
    by_contra! no
    have late:=finite_double_exclusion hf depth odd js no.1 no.2 near_
    omega
  · intro cusp
    have fold:=folded_next_step hf depth odd js
    have one:min j (2^n-j)=1:=by rcases cusp with h|h <;> omega
    rw [one,endpoint_code hf depth] at fold
    dsimp only at fold
    rw [fold]
    have big:(4:ℕ)≤2^n:=Nat.pow_le_pow_right (by decide : 0<2) depth
    exact endpoint_near hf (by omega)

#print axioms reflect_code
#print axioms endpoint_code
#print axioms endpoints_iff_second_near
end MinkowskiSeparation.Stern

