import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 1152231965900047, 3, 127, 2535699361746490, 3, 67, 7, 3, 109, 5, 3, 17, 13, 3, 5, 3774611497615706, 3, 11, 59, 3, 7, 331, 3, 4025213817437121, 5, 3, 91213180390044, 7, 3, 5, 71]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23603 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23603 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 188825≤d) (hi : d<189081) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23603+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
