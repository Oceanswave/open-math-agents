import RunLengthGrid
import SharpContinuantAudit
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set

theorem length_score_budget {rs:List ℕ} {K:ℕ} (pos:∀r∈rs,0<r) (cap:(den rs).1^2≤K*2^rs.sum):
    lengthScore rs≤64*(rs.sum+K):=by
  have g:(2:ℕ)^lengthScore rs≤(den rs).1^128:=by exact_mod_cast grid_word rs pos
  have two:K≤2^K:=Nat.le_of_lt (Nat.lt_two_pow_self)
  have bound:K*2^rs.sum≤2^(rs.sum+K):=by
    rw [pow_add,Nat.mul_comm];exact Nat.mul_le_mul_left _ two
  have up:=Nat.pow_le_pow_left (cap.trans bound) 64
  rw [←pow_mul,←pow_mul,show 2*64=128 by decide,Nat.mul_comm (rs.sum+K)] at up
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (g.trans up)

theorem length_score_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃x∈Icc a b,f x=x ∧ ∃ C:ℕ,∀ (bit:Bool) (rs:List ℕ),(∀r∈rs,0<r) →
      index bit rs<2^rs.sum → Located rs.sum (index bit rs) x → lengthScore rs≤64*rs.sum+C:=by
  obtain ⟨x,hx,fx,K,bound⟩:=bounded_witness hf ha hb ab fa fb
  refine ⟨x,hx,fx,64*K,fun bit rs pos fit loc=>?_⟩
  have c:=bound _ _ fit loc
  change (max (mesh rs.sum (index bit rs)).b (mesh rs.sum (index bit rs)).d)^2≤_ at c
  rw [maximum rs bit pos] at c
  simpa only [Nat.mul_add] using length_score_budget pos c

theorem five_of_length_scores (each:∀f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀x∈Ioo (5/12:ℝ) (3/7),f x=x → ∀C:ℕ,∃(bit:Bool) (rs:List ℕ),(∀r∈rs,0<r) ∧
      index bit rs<2^rs.sum ∧ Located rs.sum (index bit rs) x ∧ 64*rs.sum+C<lengthScore rs):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_signed_covers.mpr
  intro f hf
  apply (unique_iff_signed_covers hf).mp
  rintro ⟨a,wa,b,wb,ab,fa,fb⟩
  have half {v:ℝ} (hv:v∈Ioo (5/12:ℝ) (3/7)):v∈Ioo (0:ℝ) (1/2):=⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨x,mem,fx,C,all_⟩:=length_score_witness hf (half wa) (half wb) ab fa fb
  obtain ⟨bit,rs,pos,fit,loc,high⟩:=each f hf x ⟨wa.1.trans_le mem.1,mem.2.trans_lt wb.2⟩ fx C
  exact (not_lt_of_ge (all_ bit rs pos fit loc)) high

#print axioms gain_step
#print axioms long_gain_attained
#print axioms length_product_bound
#print axioms grid_gain
#print axioms grid_word
#print axioms length_score_budget
#print axioms length_score_witness
#print axioms five_of_length_scores
end MinkowskiSeparation.RunGrowth.Continuant

