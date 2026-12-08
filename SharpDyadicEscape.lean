import SevenDigitGapCriterion
import OrbitDenominators
open private MinkowskiSeparation.MixedGrowth.before_mesh_iff MinkowskiSeparation.MixedGrowth.after_mesh_iff from DyadicFanCoordinates
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem fib_below_grid {n : ℕ} (deep : 2 ≤ n) : Nat.fib (n+2) < 2^n := by
  induction n,deep using Nat.le_induction with
  | base=>decide
  | succ n _ ih=>
    have stepfib:Nat.fib (n+1+2)=Nat.fib (n+1)+Nat.fib (n+2):=Nat.fib_add_two (n:=n+1)
    have l:Nat.fib (n+1) ≤ Nat.fib (n+2):=Nat.fib_le_fib_succ
    rw [stepfib,pow_succ]
    omega

theorem step_ne_unit {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) : normalizedStep f n j≠1 := by
  have M:0 < (2:ℝ)^n:=by positivity
  have fit:j < 2^n:=by exact_mod_cast (div_lt_one M).mp (win.2.trans (by norm_num))
  have pos:0 < j:=by exact_mod_cast (div_pos_iff_of_pos_right M).mp ((by norm_num : (0:ℝ) < 5/12).trans win.1)
  have big:2 ≤ n:=by
    by_contra! sm
    interval_cases n
    · norm_num at fit;omega
    · norm_num at fit
      have hj:j=1:=by omega
      subst j;norm_num at win
  intro eq
  have id:(2:ℝ)^n*((j:ℝ)/2^n)=j:=by field_simp
  have mag:|(2:ℝ)^n*f ((j:ℝ)/2^n)-j|=1:=by
    nth_rw 2 [←id]
    rw [←mul_sub,abs_mul,abs_of_pos M]
    exact eq
  have no (u:ℕ) (val:f ((j:ℝ)/2^n)=(u:ℝ)/2^n) : False:=
    (not_le_of_gt (fib_below_grid big)) (Orbit.denominator_growth hf odd fit.le val)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp mag with plus|minus
  · apply no (j+1)
    apply (eq_div_iff M.ne').mpr
    push_cast;linarith only [plus]
  · apply no (j-1)
    apply (eq_div_iff M.ne').mpr
    rw [Nat.cast_sub pos,Nat.cast_one]
    linarith only [minus]

noncomputable def motion (f : ℝ → ℝ) (n j k : ℕ) : ℝ :=
  (2:ℝ)^n * |(f^[k]) ((j:ℝ)/2^n)-(j:ℝ)/2^n|

theorem outside_next {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (jp : 0 < j) (fit : j < 2^n) {x : ℝ} (unit : x∈Icc (0:ℝ) 1)
    (out : x < point n (j-1) ∨ point n (j+1) < x) :
    1 < (2:ℝ)^n * |f x-(j:ℝ)/2^n| := by
  have M:0 < (2:ℝ)^n:=by positivity
  have ei:(2:ℝ)^n*((j:ℝ)/2^n)=j:=by field_simp
  rw [←abs_of_pos M,←abs_mul,mul_sub,abs_of_pos M,ei]
  rcases out with l|r
  · have v:=(MinkowskiSeparation.MixedGrowth.before_mesh_iff hf unit (show j-1 ≤ 2^n by omega)).mpr l
    have h:=(lt_div_iff₀ M).mp v
    rw [Nat.cast_sub jp,Nat.cast_one] at h
    exact (by linarith only [h] : 1 < -((2:ℝ)^n*f x-j)).trans_le (neg_le_abs _)
  · have v:=(MinkowskiSeparation.MixedGrowth.after_mesh_iff hf unit (show j+1 ≤ 2^n by omega)).mpr r
    have h:=(div_lt_iff₀ M).mp v
    rw [Nat.cast_add,Nat.cast_one] at h
    exact (by linarith only [h] : 1 < (2:ℝ)^n*f x-j).trans_le (le_abs_self _)

theorem dyadic_image_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (n j t k : ℕ) (fit : j ≤ 2^n) (code : Orbit.question j (2^n)=(k,t)) :
    f ((j:ℝ)/2^n)=(k:ℝ)/2^t := by
  have val:=Orbit.question_eq hf j (2^n) (Nat.two_pow_pos n) fit
  rw [code] at val
  simpa only [Orbit.dyad,Nat.cast_pow,Nat.cast_ofNat] using val


theorem two_431 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : 1 < motion f 10 431 2 := by
  have val:=dyadic_image_code hf 10 431 26 28311545 (by decide) (by decide +kernel)
  change 1 < (2:ℝ)^10 * |f (f (((431:ℕ):ℝ)/2^10))-((431:ℕ):ℝ)/2^10|
  rw [val]
  apply outside_next (n:=10) (j:=431) hf (by decide) (by decide) (by norm_num)
  apply Or.inr
  have vertexEq:vertex 10 (431+1)=(8,19):=by decide +kernel
  rw [point,vertexEq]
  norm_num

theorem two_861 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : 1 < motion f 11 861 2 := by
  have val:=dyadic_image_code hf 11 861 20 441089 (by decide) (by decide +kernel)
  change 1 < (2:ℝ)^11 * |f (f (((861:ℕ):ℝ)/2^11))-((861:ℕ):ℝ)/2^11|
  rw [val]
  apply outside_next (n:=11) (j:=861) hf (by decide) (by decide) (by norm_num)
  apply Or.inr
  have vertexEq:vertex 11 (861+1)=(37,88):=by decide +kernel
  rw [point,vertexEq]
  norm_num

theorem two_13775 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : 1 < motion f 15 13775 2 := by
  have val:=dyadic_image_code hf 15 13775 32 1805647829 (by decide) (by decide +kernel)
  change 1 < (2:ℝ)^15 * |f (f (((13775:ℕ):ℝ)/2^15))-((13775:ℕ):ℝ)/2^15|
  rw [val]
  apply outside_next (n:=15) (j:=13775) hf (by decide) (by decide) (by norm_num)
  apply Or.inr
  have vertexEq:vertex 15 (13775+1)=(66,157):=by decide +kernel
  rw [point,vertexEq]
  norm_num

theorem two_55099 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : 1 < motion f 17 55099 2 := by
  have val:=dyadic_image_code hf 17 55099 43 3697572577279 (by decide) (by decide +kernel)
  change 1 < (2:ℝ)^17 * |f (f (((55099:ℕ):ℝ)/2^17))-((55099:ℕ):ℝ)/2^17|
  rw [val]
  apply outside_next (n:=17) (j:=55099) hf (by decide) (by decide) (by norm_num)
  apply Or.inl
  have vertexEq:vertex 17 (55099-1)=(520,1237):=by decide +kernel
  rw [point,vertexEq]
  norm_num

theorem later_27 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    motion f 6 27 2=167/256 ∧ 1 < motion f 6 27 3 := by
  have first:=dyadic_image_code hf 6 27 9 217 (by decide) (by decide +kernel)
  have second:=dyadic_image_code hf 9 217 14 7079 (by decide) (by decide +kernel)
  constructor
  · change (2:ℝ)^6 * |f (f (((27:ℕ):ℝ)/2^6))-((27:ℕ):ℝ)/2^6|=_
    rw [first,second];norm_num
  · change 1 < (2:ℝ)^6 * |f (f (f (((27:ℕ):ℝ)/2^6)))-((27:ℕ):ℝ)/2^6|
    rw [first,second]
    apply outside_next (n:=6) (j:=27) hf (by decide) (by decide) (by norm_num)
    apply Or.inr
    have vertexEq:vertex 6 (27+1)=(3,7):=by decide +kernel
    rw [point,vertexEq]
    norm_num

def escapeTime (n j : ℕ) : ℕ := if (n,j)=(6,27) then 3 else if (n,j)∈fiveReturns then 2 else 1

theorem exact_escape_time {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (cap : n ≤ 11432464) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    1 < motion f n j (escapeTime n j) ∧ ∀ k < escapeTime n j,motion f n j k < 1 := by
  have zero:motion f n j 0=0:=by simp [motion]
  have one:motion f n j 1=normalizedStep f n j:=by simp [motion,normalizedStep]
  by_cases listed:(n,j)∈fiveReturns
  · have h1:=((mesh_step_census hf odd cap win).1).mpr listed
    rcases (show (n=6 ∧ j=27) ∨ (n=10 ∧ j=431) ∨ (n=11 ∧ j=861) ∨ (n=15 ∧ j=13775) ∨ (n=17 ∧ j=55099) by
      simpa only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] using listed) with h|h|h|h|h
    all_goals obtain ⟨rfl,rfl⟩:=h
    · change 1 < motion f 6 27 3 ∧ _
      refine ⟨(later_27 hf).2,?_⟩
      intro k hk;change k < 3 at hk
      interval_cases k
      · rw [zero];norm_num
      · rwa [one]
      · rw [(later_27 hf).1];norm_num
    all_goals
      first | refine ⟨two_431 hf,?_⟩ | refine ⟨two_861 hf,?_⟩ | refine ⟨two_13775 hf,?_⟩ | refine ⟨two_55099 hf,?_⟩
      intro k hk;change k < 2 at hk
      interval_cases k
      · rw [zero];norm_num
      · rwa [one]
  · have other:(n,j)≠(6,27):=fun h=>listed (h ▸ (by decide : (6,27)∈fiveReturns))
    rw [escapeTime,if_neg other,if_neg listed]
    refine ⟨?_,?_⟩
    · rw [one];exact lt_of_le_of_ne (le_of_not_gt (fun h=>listed ((mesh_step_census hf odd cap win).1.mp h))) (step_ne_unit hf odd win).symm
    · intro k hk;rw [show k=0 by omega,zero];norm_num

#print axioms step_ne_unit
#print axioms exact_escape_time
end MinkowskiSeparation.CenterGrowth
