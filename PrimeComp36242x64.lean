import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [16979714768845449, 5, 3, 7, 17, 3, 5, 11, 3, 79, 7, 3, 12195180179883817, 4938423401828923, 3, 22465711080994561, 5, 3, 11, 263, 3, 5, 20647371982344073, 3, 7, 2176039217457996, 3, 257, 16686488789520422, 3, 61, 5, 3, 8665682341502309, 4566971248170134, 3, 5, 4452876859928746, 3, 9166209225147054, 11, 3, 281, 53, 3, 7, 5, 3, 41, 13, 3, 5, 7, 3, 2716744787036653, 17, 3, 20643661827700875, 149, 3, 83, 5, 3, 7038407078264044]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36242 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36242 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 289937≤d) (hi : d<290449) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36242+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
