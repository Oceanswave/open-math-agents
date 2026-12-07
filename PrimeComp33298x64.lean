import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 271, 14244665991157684, 3, 10972974730372473, 5, 3, 7, 9215594068710882, 3, 5, 439, 3, 297141613574427, 7, 3, 13, 9461307880339092, 3, 47, 5, 3, 149, 31, 3, 5, 23, 3, 7, 13, 3, 17390031681129717, 8231020890550041, 3, 467, 5, 3, 18788790321376097, 1319152582101271, 3, 5, 17, 3, 43, 359, 3, 61, 11, 3, 7, 5, 3, 14805316587600173, 367, 3, 5, 7, 3, 11, 59, 3, 103, 37, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33298 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33298 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 266385≤d) (hi : d<266897) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33298+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
