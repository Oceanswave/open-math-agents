import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [379, 7, 3, 257, 44745317933320013, 3, 59979202567343550, 5, 3, 277, 13, 3, 5, 17, 3, 7, 43, 3, 11, 61, 3, 373, 5, 3, 69520797039669542, 27469948532788524, 3, 5, 23194603157192986, 3, 17, 17730311025374355, 3, 32859309754987416, 89, 3, 7, 5, 3, 19, 11, 3, 5, 7, 3, 43750578750105254, 163, 3, 109, 13, 3, 11, 5, 3, 83, 47, 3, 5, 19, 3, 503, 23, 3, 37, 7, 3, 25105576166331920, 5, 3, 233, 47122305542956068, 3, 5, 11, 3, 13, 11644752268335477, 3, 7, 59, 3, 17, 5, 3, 11, 7, 3, 5, 13, 3, 48777660708000259, 30729369789486677, 3, 401, 46921199416489412, 3, 19, 5, 3, 7, 37, 3, 5, 58272765680019333, 3, 14114692548046412, 7, 3, 131, 733765786808078, 3, 31, 5, 3, 13, 17, 3, 5, 39194811308233419, 3, 7, 44917826292769772, 3, 89, 97, 3, 29, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51686 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51686 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 413489≤d) (hi : d<414513) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51686+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
