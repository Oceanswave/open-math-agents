import MirrorSeed
namespace PrimeFourthCover.Mirror
open PrimeFourthRows PrimeFourthBand
set_option maxRecDepth 35000 in
set_option maxHeartbeats 14000000 in
private def dots77 : (mark 77 8 312388724 >>> 202352051) &&& ((1 <<< (312388724-202352051))-1)=(1 <<< (312388724-202352051))-1 := by decide +kernel

theorem upper69 (q : ℕ) (lo : 1307673851 ≤ q) (hi : q ≤ 1417710523) : Reach 69 q := by
  apply complement (k:=69) (total:=1620062574) (by decide : 0 < 312388724) (by decide : 8 ≤ 77) (by decide +kernel) (by decide +kernel)
    (by rw [primes_explicit];decide +kernel) (by decide +kernel) (by decide) dots77 q <;> omega
end PrimeFourthCover.Mirror
