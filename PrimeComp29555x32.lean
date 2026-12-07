import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [101, 10264437902794452, 3, 5, 89, 3, 11, 61, 3, 163, 17, 3, 7, 5, 3, 13, 19, 3, 5, 7, 3, 6285687231875920, 151, 3, 83, 4922465438391624, 3, 17, 5, 3, 2620228965026396, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29555 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29555 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 236441≤d) (hi : d<236697) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29555+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
