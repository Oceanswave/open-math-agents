import FullJumpConfinement
import RationalGapExponent1143286
import PrimitiveTailCriterion
import RationalSeparationAudit
namespace MinkowskiSeparation.Jump
open OMA.S_oeis_a048820 Strong
theorem confined_two_million {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {p q:ℕ} (hp:0<p) (pq:p<q) (cop:p.Coprime q) (large:19<q)
    (bad:|f ((p:ℝ)/q)-(p:ℝ)/q| ≤ 1/(2*(q:ℝ)^2)) :
    ∃ r:ℕ,(r=p ∨ r=q-p) ∧ (∃ u v:ℕ,0<u ∧ 0<v ∧ r=cell2000005.a*u+cell2000005.c*v ∧ q=cell2000005.b*u+cell2000005.d*v) ∧
    (cell2000005.j:ℝ)/cell2000005.m ≤ f ((r:ℝ)/q) ∧ f ((r:ℝ)/q) ≤ ((cell2000005.j:ℝ)+1)/cell2000005.m := confined_global capture2000005 hf hp pq cop large bad
theorem integer_confined_two_million {Q : ℕ→ℕ→ℕ×ℕ} (hQ:Laws Q) {p q:ℕ}
    (left:27549*q<65536*p) (right:65536*p<27550*q)
    (close : let z:=Q p q
      q*(z.1*q) < 2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2) < 2^z.2+q*(z.1*q)) :
    cell2000005.b+cell2000005.d≤q ∧ (∃ u v:ℕ,0<u ∧ 0<v ∧ p=cell2000005.a*u+cell2000005.c*v ∧ q=cell2000005.b*u+cell2000005.d*v) ∧
      let z:=Q p q
      cell2000005.j*2^z.2 ≤ cell2000005.m*z.1 ∧ cell2000005.m*z.1 ≤ (cell2000005.j+1)*2^z.2 := confined_integer capture2000005 hQ left right close
theorem cell_dyadic_scale : cell2000005.m=2^2000005:=by decide +kernel
end MinkowskiSeparation.Jump
#print axioms MinkowskiSeparation.Jump.global1143286
#print axioms MinkowskiSeparation.Jump.local1143286
#print axioms MinkowskiSeparation.Jump.confined_two_million
#print axioms MinkowskiSeparation.Jump.integer_confined_two_million
#print axioms MinkowskiSeparation.Jump.cell_dyadic_scale
#print axioms MinkowskiSeparation.Strong.primitive_equivalence
#print axioms MinkowskiSeparation.Strong.evaluate_path
