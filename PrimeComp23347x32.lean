import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 3412839818640954, 3, 7, 127, 3, 83, 5043824415288492, 3, 11, 5, 3, 17, 3758357852853484, 3, 5, 409, 3, 107, 131, 3, 13, 31, 3, 7, 5, 3, 41, 3985410231336808, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23347 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23347 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 186777≤d) (hi : d<187033) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23347+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
