import FareyFrontier12000000Span
import OrderedRationalSeparation
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem frontier_witness_12000000 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃p q:ℕ,2^6859316<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      170*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<21:=by
  obtain ⟨p,q,large,cop,win,gap⟩:=counterexample_requires_ancestor_witness hf extra
  refine ⟨p,q,?_,cop,win,gap⟩
  have huge:19<2^5716233:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
  by_contra! bounded
  have base:=Jump.global6859316 hf pp pq cop (huge.trans large) bounded
  have h:=(div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos qp))).mp base
  linarith only [gap,h]

theorem reversal_frontier_12000000 {n i:ℕ} (rev:reversedEdge n i):13718631<n:=
  (frontier_span_12000000 MinkowskiConstruction.exists_question (Nat.lt_succ_self i) rev.1
    rev.2.1 rev.2.2.1 rev.2.2.2.1 rev.2.2.2.2).2

#print axioms frontier_witness_12000000
#print axioms reversal_frontier_12000000
#print axioms MinkowskiSeparation.Bisection.lower_forced_digits_12000000
#print axioms MinkowskiSeparation.Jump.global6859316
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
