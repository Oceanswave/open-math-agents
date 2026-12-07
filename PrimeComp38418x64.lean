import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 20180606700067051, 379, 3, 5, 97, 3, 19254783030296760, 11, 3, 7, 23, 3, 131, 5, 3, 22984889115779311, 7, 3, 5, 17, 3, 1214377895477957, 22712163804892382, 3, 19, 457, 3, 4145025581156338, 5, 3, 7, 20060691236647802, 3, 5, 238790692602188, 3, 17, 7, 3, 89, 11, 3, 13, 5, 3, 127, 37, 3, 5, 467, 3, 7, 29, 3, 233, 13, 3, 18903839534751687, 5, 3, 73, 211]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38418 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38418 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 307345≤d) (hi : d<307857) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38418+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
