import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 433, 3, 5, 61, 3, 43, 11, 3, 5079571590040741, 31, 3, 7, 5, 3, 11425357379150398, 12673379755093290, 3, 5, 7, 3, 79098982917119665, 17, 3, 13, 31486056718330660, 3, 661, 5, 3, 57301142627557391, 311, 3, 5, 487, 3, 89284852331068684, 13, 3, 17, 7, 3, 3786724408754341, 5, 3, 1455163220167660, 23, 3, 5, 29, 3, 11, 19, 3, 7, 463, 3, 37, 5, 3, 41, 7, 3, 5, 73123380750522278, 3, 431, 61395315965360318, 3, 23, 30954070303380197, 3, 31, 5, 3, 7, 13, 3, 5, 307, 3, 127, 7, 3, 11, 70326491245426263, 3, 347, 5, 3, 17, 53, 3, 5, 37, 3, 7, 6885101214227794, 3, 24670582047093255, 71, 3, 13, 5, 3, 86764076990459364, 11, 3, 5, 19, 3, 87589807932278697, 89067519251414459, 3, 40516566132796498, 13, 3, 7, 5, 3, 61397471735774638, 25287450626642379, 3, 5, 7, 3, 61, 67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55910 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55910 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 447281≤d) (hi : d<448305) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55910+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
