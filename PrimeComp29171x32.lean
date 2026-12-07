import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [109, 19, 3, 17, 7, 3, 8151634342714153, 5, 3, 13, 47, 3, 5, 23, 3, 10533821514248178, 11, 3, 7, 293, 3, 29, 5, 3, 311, 7, 3, 5, 191, 3, 8739095929942349, 8580888888864959]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29171 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29171 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 233369≤d) (hi : d<233625) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29171+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
