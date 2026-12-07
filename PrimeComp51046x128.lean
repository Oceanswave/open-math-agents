import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 251, 5, 3, 7, 149, 3, 5, 22227475268017455, 3, 233, 7, 3, 13, 19, 3, 20002251288113047, 5, 3, 139, 11, 3, 5, 57886993613875869, 3, 7, 13, 3, 487, 103, 3, 11, 5, 3, 23, 167, 3, 5, 31, 3, 43345141595699058, 17, 3, 31600026952765593, 113, 3, 7, 5, 3, 61, 55422176570085500, 3, 5, 7, 3, 33298695803184655, 53591622046863464, 3, 17, 43108296684582857, 3, 24604270685166881, 5, 3, 11, 13, 3, 5, 63669036051611470, 3, 29, 19, 3, 47647920064139298, 7, 3, 241, 5, 3, 53, 23, 3, 5, 26899048501752942, 3, 97, 11, 3, 7, 32827919840727171, 3, 13, 5, 3, 38158379807554687, 7, 3, 5, 57650696210749895, 3, 31, 27639621817888126, 3, 23, 13, 3, 508200684765790, 5, 3, 7, 61, 3, 5, 83, 3, 6909423014217555, 7, 3, 191, 11, 3, 61301291429513560, 5, 3, 151, 28026601116148775, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51046 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51046 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 408369≤d) (hi : d<409393) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51046+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
