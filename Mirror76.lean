import MirrorSeed
namespace PrimeFourthCover.Mirror
open PrimeFourthRows PrimeFourthBand
set_option maxRecDepth 35000 in
set_option maxHeartbeats 14000000 in
private def dots76 : (mark 76 8 291190781 >>> 85756497) &&& ((1 <<< (291190781-85756497))-1)=(1 <<< (291190781-85756497))-1 := by decide +kernel

theorem upper68 (q : ℕ) (lo : 1212276240 ≤ q) (hi : q ≤ 1417710523) : Reach 68 q := by
  apply complement (k:=68) (total:=1503467020) (by decide : 0 < 291190781) (by decide : 8 ≤ 76) (by decide +kernel) (by decide +kernel)
    (by rw [primes_explicit];decide +kernel) (by decide +kernel) (by decide) dots76 q <;> omega
end PrimeFourthCover.Mirror
