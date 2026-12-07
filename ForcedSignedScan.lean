import ForcedFareyPrefix
import CertifiedSignedScan
open private MinkowskiSeparation.Bisection.locked_forced from ForcedFareyPrefix
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
private theorem extend_index {s:Box} {a n j:ℕ} (prior:through a) (hs:Locked s)
    (hn:Locked (mesh n j)) (scale:s.m=2^a) (size:j < 2^n)
    (arith:s.m ≤ 2^n ∧ j*s.b < 2^n*s.a ∧ 2^n*s.c < (j+1)*s.d):through n:=
  through_step prior hs hn scale rfl size arith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem through3429736:through 3429736:=extend_index (s:=cell3000000) (a:=3000000) (j:=forcedIndex)
  through3000000 locked3000000 MinkowskiSeparation.Bisection.locked_forced (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

theorem forced_scan (n:ℕ) (early:16+n < 3429736):
    (possible (other (registers n)) ↔ n=0) ∧ extinct 1 (other (registers n))=true:=by
  by_cases z:n=0
  · subst n;exact ⟨⟨fun _=>rfl,fun _=>by decide +kernel⟩,by decide +kernel⟩
  · have stop:=no_other_of_single n (through3429736 (16+n+1) (by omega) (by omega))
    exact ⟨⟨fun p=>(stop p).elim,fun b=>(z b).elim⟩,by simp [stop]⟩
#print axioms forced_scan
end MinkowskiSeparation.Bisection

