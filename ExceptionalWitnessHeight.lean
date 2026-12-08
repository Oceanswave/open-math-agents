import ExceptionalIntegerCriterion
import RationalGapExponent5716233
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem exceptional_witness_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (w:integerWitness p q):2^5716233 < q:=by
  obtain ⟨pp,pq,cop,lo,hi,sm⟩:=w
  have large:19 < q:=by
    by_contra! low
    have pos:p=8 ∧ q=19:=by omega
    obtain ⟨rfl,rfl⟩:=pos
    exact (show ¬(let v:=Orbit.question 8 19;8*(19:ℤ)^2*|(19:ℤ)*v.1-(2:ℤ)^v.2*8| < (2:ℤ)^v.2) by decide +kernel) sm
  by_contra! limit
  have gap:=MinkowskiSeparation.Jump.global5716233 hf pp pq cop large limit
  have tiny:=(MinkowskiSeparation.MixedGrowth.integer_gap hf pp pq).mp sm
  have qr:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  have q1:1≤(q:ℝ):=by exact_mod_cast pp.trans pq
  have cmp:1/(8*(q:ℝ)^3)≤1/(2*(q:ℝ)^2):=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right q1 (sq_nonneg (q:ℝ)),sq_nonneg (q:ℝ)]
  exact (not_lt_of_ge cmp) (gap.trans tiny)

#print axioms exceptional_witness_height
end MinkowskiSeparation.MixedGrowth

