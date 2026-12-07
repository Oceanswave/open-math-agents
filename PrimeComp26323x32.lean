import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 197, 84351308574036, 3, 11, 5, 3, 37, 313, 3, 5, 191, 3, 59, 109, 3, 2404251113212520, 7, 3, 83, 5, 3, 4230713917925724, 13, 3, 5, 11, 3, 1505007227912318, 17, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26323 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26323 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 210585≤d) (hi : d<210841) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26323+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
