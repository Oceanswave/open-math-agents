import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 21990614943198750, 3, 5, 439, 3, 5018710578314806, 47, 3, 7, 17896943860590482, 3, 23, 5, 3, 13, 7, 3, 5, 37, 3, 30589523848614694, 11, 3, 8530887441785738, 18664732771550322, 3, 197, 5, 3, 7, 389, 3, 5, 31, 3, 19, 7, 3, 30839698834695314, 2498183635043755, 3, 61, 5, 3, 17, 27894318238175863, 3, 5, 41, 3, 7, 53, 3, 13, 11, 3, 20955903901459870, 5, 3, 6158883844231291, 29, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39890 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39890 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 319121≤d) (hi : d<319633) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39890+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
