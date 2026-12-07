import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 37, 11, 3, 13, 5, 3, 29, 43, 3, 5, 4215812454762959, 3, 7, 23, 3, 53, 13, 3, 17, 5, 3, 5264694870081265, 227, 3, 5, 191, 3, 103, 19, 3, 5183236097192356]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23443 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23443 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 187545≤d) (hi : d<187801) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23443+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
