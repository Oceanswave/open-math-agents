import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 13, 3, 7, 726755339434948, 3, 103, 439, 3, 3003257781879127, 5, 3, 53, 43, 3, 5, 19, 3, 23, 5045193624486802, 3, 3123804801047924, 11, 3, 7, 5, 3, 13, 2256262268248416, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24083 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24083 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 192665≤d) (hi : d<192921) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24083+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
