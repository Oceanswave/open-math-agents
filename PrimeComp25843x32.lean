import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 47, 199, 3, 19, 5, 3, 7, 73, 3, 5, 11, 3, 131, 7, 3, 17, 443, 3, 8595675458992226, 5, 3, 11, 19, 3, 5, 3139494852795085, 3, 7, 23, 3, 6587669881776978]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25843 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25843 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 206745≤d) (hi : d<207001) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25843+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
