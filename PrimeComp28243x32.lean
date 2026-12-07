import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 10354795731249737, 3, 4942407527577228, 5, 3, 4068777793172335, 7, 3, 5, 37, 3, 17, 13, 3, 331, 19, 3, 311, 5, 3, 7, 8849901918963253, 3, 5, 139, 3, 10520476472188879, 7, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28243 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28243 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 225945≤d) (hi : d<226201) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28243+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
