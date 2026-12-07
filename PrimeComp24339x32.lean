import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2092721045715037, 3, 5364405861767626, 193, 3, 13, 7, 3, 11, 5, 3, 83, 2254377638637960, 3, 5, 23, 3, 271, 13, 3, 7, 53, 3, 31, 5, 3, 19, 7, 3, 5, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24339 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24339 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 194713≤d) (hi : d<194969) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24339+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
