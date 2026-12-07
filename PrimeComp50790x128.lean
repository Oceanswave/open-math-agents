import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [61, 3, 347, 5, 3, 38495170053587928, 251, 3, 5, 13, 3, 47, 11, 3, 23, 7, 3, 53, 5, 3, 38890443194593173, 67, 3, 5, 61091706107694779, 3, 223, 73, 3, 7, 6960751786091048, 3, 67204919962656266, 5, 3, 13, 7, 3, 5, 37233555155192761, 3, 50331842915727863, 17, 3, 27984648025427056, 11, 3, 20236333036348071, 5, 3, 7, 25769362245161353, 3, 5, 137, 3, 11, 7, 3, 17, 23, 3, 9656521104606119, 5, 3, 29, 419, 3, 5, 52207910105665658, 3, 7, 109, 3, 13, 107, 3, 31, 5, 3, 19, 37429760943794964, 3, 5, 57852747381490201, 3, 353, 13, 3, 11, 59, 3, 7, 5, 3, 43, 41, 3, 5, 7, 3, 383, 1440339394320687, 3, 46006325992452137, 47, 3, 33622212076704075, 5, 3, 17, 11, 3, 5, 6400443227696877, 3, 41133574349019843, 50485382470646205, 3, 48900413957975060, 7, 3, 11, 5, 3, 23624539353121837, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50790 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50790 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 406321≤d) (hi : d<407345) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50790+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
