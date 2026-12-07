import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [43, 3, 2528613989151151, 11, 3, 3588458655023512, 17, 3, 7, 5, 3, 1667306754831677, 139, 3, 5, 7, 3, 239, 3047539574653282, 3, 89, 31, 3, 17, 5, 3, 23, 13, 3, 5, 5558449811558570, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22419 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22419 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 179353≤d) (hi : d<179609) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22419+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
