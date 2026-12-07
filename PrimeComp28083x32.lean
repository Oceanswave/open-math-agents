import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 83, 17, 3, 5, 19, 3, 3948797457493435, 2225084360715597, 3, 317, 43, 3, 7, 5, 3, 47, 13, 3, 5, 7, 3, 37, 71, 3, 11, 2113527523004726, 3, 3882046894519739, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28083 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28083 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 224665≤d) (hi : d<224921) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28083+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
