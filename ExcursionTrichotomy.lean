import ExcursionNine
import ExcursionRationalContacts
namespace MinkowskiSeparation.Bisection.Excursion
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 MinkowskiSeparation.Bisection.FanDecision

theorem witness_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M E:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):
    E < critical f q e M ↔ ∃ h i:ℕ,0 < i ∧ i ≤ 2^h ∧ E < sample q e M h i:=by
  constructor
  · intro h
    obtain ⟨u,hu,val,_⟩:=critical_attained (M:=M) hf qp ep
    have diff:0 < critical f q e M-E:=sub_pos.mpr h
    obtain ⟨k,scale⟩:=pow_unbounded_of_one_lt (1/(M*(critical f q e M-E))) (by norm_num : (1:ℝ)<2)
    have prec:1/((2:ℝ)^k*M)<critical f q e M-E:=by
      apply (div_lt_iff₀ (mul_pos (by positivity) Mp)).mpr
      nlinarith only [(div_lt_iff₀ (mul_pos Mp diff)).mp scale]
    obtain ⟨i,ip,sz,bound⟩:=sample_ceiling hf qp ep Mp k hu
    rw [val] at bound
    exact ⟨k,i,ip,sz,by linarith only [prec,bound]⟩
  · rintro ⟨h,i,_,sz,lt⟩
    rw [sample_exact hf sz] at lt
    exact lt.trans_le (le_critical hf qp ep (mesh_value hf sz).1)

theorem exact_contact_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M E:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):
    critical f q e M=E ↔
      (∀ h i:ℕ,0 < i → i ≤ 2^h → sample q e M h i ≤ E) ∧
      (∀ h:ℕ,∃ i:ℕ,0 < i ∧ i ≤ 2^h ∧ E ≤ sample q e M h i+1/((2:ℝ)^h*M)):=by
  have lo:=witness_iff (E:=E) hf qp ep Mp
  have hi:critical f q e M < E ↔ ∃ h:ℕ,∀ i:ℕ,0 < i → i ≤ 2^h →
      sample q e M h i+1/((2:ℝ)^h*M) < E:= (critical_lt_iff hf qp ep).trans (strict_iff_grid hf qp ep Mp)
  constructor
  · intro eq
    have noLo:=mt lo.mpr (not_lt_of_ge eq.le)
    have noHi:=mt hi.mpr (not_lt_of_ge eq.ge)
    push_neg at noLo noHi
    exact ⟨noLo,noHi⟩
  · rintro ⟨left_,right_⟩
    apply le_antisymm
    · by_contra! gt
      obtain ⟨h,i,ip,sz,bad⟩:=lo.mp gt
      exact (not_lt_of_ge (left_ h i ip sz)) bad
    · by_contra! lt
      obtain ⟨h,all⟩:=hi.mp lt
      obtain ⟨i,ip,sz,bad⟩:=right_ h
      exact (not_lt_of_ge bad) (all i ip sz)

theorem tangency_level {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ)
    (few:¬hasNine f) (live:persistent (other (registers n))):
    critical f (medDen n) (outerDen (registers n)) (2^(17+n))=|f (medPoint n)-medPoint n|:=by
  apply le_antisymm
  · exact le_of_not_gt (fun h=>few (nine_of_excursion hf n h))
  · by_contra! lo
    obtain ⟨d,dead⟩:=(critical_sibling hf n).mpr lo
    have alive:=live d
    rw [dead] at alive;contradiction

#print axioms witness_iff
#print axioms exact_contact_iff
#print axioms tangency_level
end MinkowskiSeparation.Bisection.Excursion
