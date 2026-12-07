import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 15882634523935348, 3, 11, 29, 3, 1219026016290373, 7, 3, 23, 5, 3, 17652714016373477, 17, 3, 5, 257, 3, 359, 13473426487346304, 3, 7, 2812073012916876, 3, 41, 5, 3, 61, 7, 3, 5, 19274022483404874, 3, 29, 13, 3, 11, 902446662508875, 3, 349, 5, 3, 7, 67, 3, 5, 83, 3, 449, 7, 3, 401, 73, 3, 439648038050809, 5, 3, 47, 11, 3, 5, 1550821872571986, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33682 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33682 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 269457≤d) (hi : d<269969) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33682+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
