import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7132369996704573, 3, 3898680552888764, 7, 3, 13, 67, 3, 11, 5, 3, 29, 1508673972382754, 3, 5, 239, 3, 7, 13, 3, 43, 17, 3, 2328760209551851, 5, 3, 5780271018736237, 131, 3, 5, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26483 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26483 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 211865≤d) (hi : d<212121) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26483+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
