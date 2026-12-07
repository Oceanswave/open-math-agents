import GapJump3000000
import RationalJumpInteger
namespace MinkowskiSeparation.Jump
open OMA.S_oeis_a048820
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem threshold : 2^1714869<(cell3000000).b+(cell3000000).d:=by decide +kernel
theorem global1714869 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (hp:0<p) (pq:p<q) (cop:p.Coprime q) (large:19<q) (budget:q≤2^1714869) :
    1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| := global_separation capture3000000 threshold hf hp pq cop large budget
theorem local1714869 {Q:ℕ→ℕ→ℕ×ℕ} (hQ:Strong.Laws Q) {p q:ℕ} (budget:q≤2^1714869) (l:27549*q<65536*p) (r:65536*p<27550*q) :
    let z:=Q p q
    2^z.2+q*(p*2^z.2)<q*(z.1*q) ∨ 2^z.2+q*(z.1*q)<q*(p*2^z.2):=integer_separation capture3000000 threshold hQ budget l r
#print axioms global1714869
#print axioms local1714869
end MinkowskiSeparation.Jump
