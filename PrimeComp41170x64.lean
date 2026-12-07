import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 71, 227, 3, 7628824294375895, 16956695578026090, 3, 11, 5, 3, 7, 73, 3, 5, 26871780760247755, 3, 1744336319177221, 7, 3, 433, 23, 3, 13, 5, 3, 31, 139, 3, 5, 11, 3, 7, 25796604856231754, 3, 37, 13, 3, 33293773164813824, 5, 3, 11, 439, 3, 5, 53, 3, 2124448303754381, 149, 3, 419, 12135179826994597, 3, 7, 5, 3, 9172954942704408, 31, 3, 5, 7, 3, 13, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41170 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41170 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 329361≤d) (hi : d<329873) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41170+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
