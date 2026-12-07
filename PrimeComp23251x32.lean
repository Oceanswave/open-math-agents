import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 5, 3, 6218779329511537, 2342827736754875, 3, 5, 37, 3, 379, 3396642064698544, 3, 3800128360929865, 13, 3, 7, 5, 3, 5328968667470807, 83, 3, 5, 7, 3, 29, 31, 3, 43, 11, 3, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23251 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23251 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 186009≤d) (hi : d<186265) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23251+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
