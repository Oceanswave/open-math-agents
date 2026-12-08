import QuadraticBirthWitness
import OrbitGrid
open private MinkowskiSeparation.MixedGrowth.witness_data from EffectiveExceptionalPoints
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem trapped_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (w:integerWitness p q) (i:ℕ):
    |(f^[i]) ((p:ℝ)/q)-(p:ℝ)/q|<1/(2*(q:ℝ)^3):=by
  let r:ℝ:=(p:ℝ)/q
  obtain ⟨win,start⟩:=MinkowskiSeparation.MixedGrowth.witness_data hf w
  obtain ⟨x,_,_,_,_,near⟩:=exceptional_limit hf win start
  have dec (n:ℕ):SmallStep f n ((f^[n]) r) ∧ |f ((f^[n]) r)-(f^[n]) r|≤|f r-r|:=by
    induction n with
    | zero=>exact ⟨start,le_rfl⟩
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      obtain ⟨good,step⟩:=amplify_step hf ih.1
      exact ⟨good,step.trans ((by linarith only [abs_nonneg (f ((f^[n]) r)-(f^[n]) r)] : |f ((f^[n]) r)-(f^[n]) r|/2≤|f ((f^[n]) r)-(f^[n]) r|).trans ih.2)⟩
  have small:= (MinkowskiSeparation.MixedGrowth.integer_gap hf w.1 w.2.1).mp w.2.2.2.2.2
  change |f r-r|<_ at small
  have near0:=near 0
  change |x-r|≤2*|f r-r| at near0
  have neari:=near i
  change |x-(f^[i]) r|≤2*|f ((f^[i]) r)-(f^[i]) r| at neari
  have tri:=abs_sub_le ((f^[i]) r) x r
  rw [abs_sub_comm ((f^[i]) r) x] at tri
  change |(f^[i]) r-r|<_
  calc |(f^[i]) r-r|≤4*|f r-r|:=by linarith only [tri,near0,neari,(dec i).2]
       _ < 4*(1/(8*(q:ℝ)^3)):=mul_lt_mul_of_pos_left small (by norm_num)
       _ = _:=by ring

theorem escape_at_common_prefix {H m k:ℕ} (hm:m≤H) (odd:k%2=1) {f:ℝ→ℝ}
    (hf:IsMinkowskiQuestionMark f) (common:∃ J:ℕ,∀ z∈Ioo (0:ℝ) (1/2),f z=z → address z H=J)
    (mem:(k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)):
    ∃ i:ℕ,1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|:=by
  apply Orbit.empty_interior hm odd hf _ mem
  obtain ⟨J,all⟩:=common
  refine ⟨J,fun x hx fx=>?_⟩
  obtain ⟨L,R⟩:=cell_address hx.1.le H
  rw [all x hx fx] at L R
  exact ⟨L,R.le⟩

theorem escape_eleven_million {m k:ℕ} (hm:m≤11432464) (odd:k%2=1) {f:ℝ→ℝ}
    (hf:IsMinkowskiQuestionMark f) (mem:(k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)):
    ∃ i:ℕ,1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|:=
  escape_at_common_prefix hm odd hf ⟨_,fun x h fx=>lower_forced_digits_ten hf h fx⟩ mem

theorem witness_beyond_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p n H:ℕ}
    (w:integerWitness p (2^n)) (common:∃ J:ℕ,∀ z∈Ioo (0:ℝ) (1/2),f z=z → address z H=J):H<n:=by
  by_contra! small
  obtain ⟨win,_⟩:=MinkowskiSeparation.MixedGrowth.witness_data hf w
  simp only [Nat.cast_pow,Nat.cast_ofNat] at win
  have four:4≤n:=(Orbit.safe_mesh win).1
  have twod:2∣2^n:=dvd_pow_self 2 (by omega)
  have cop:=Nat.Coprime.of_dvd_right twod w.2.2.1
  have odd:=Nat.odd_iff.mp (Nat.coprime_two_right.mp cop)
  obtain ⟨i,far⟩:=escape_at_common_prefix small odd hf common win
  have near:=trapped_witness hf w i
  simp only [Nat.cast_pow,Nat.cast_ofNat] at near
  have P:0<(2:ℝ)^n:=by positivity
  have cube: (2:ℝ)^n≤((2:ℝ)^n)^3:=by simpa only [pow_one] using
    (pow_le_pow_right₀ (a:=(2:ℝ)^n) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) (by decide : 1≤3))
  exact (not_lt_of_ge (near.le.trans (one_div_le_one_div_of_le P (by linarith only [cube,pow_pos P 3])))) far

theorem fan_exceeds_whole_prefix {n i:ℕ} (w:dyadicFanTest n i):11432464<n:=
  witness_beyond_prefix MinkowskiConstruction.exists_question ((fan_test_iff n i).mp w)
    ⟨_,fun x h fx=>lower_forced_digits_ten MinkowskiConstruction.exists_question h fx⟩

#print axioms trapped_witness
#print axioms escape_eleven_million
#print axioms witness_beyond_prefix
#print axioms fan_exceeds_whole_prefix
end MinkowskiSeparation.MixedGrowth

