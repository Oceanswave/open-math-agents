import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 3, 6930589230177799, 5, 3, 11, 7, 3, 5, 8565799515198856, 3, 3426729576113112, 37, 3, 17, 6196069862474558, 3, 13, 5, 3, 7, 79, 3, 5, 19, 3, 4254463735640586, 7, 3, 6448110685631793, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26355 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26355 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 210841≤d) (hi : d<211097) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26355+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
