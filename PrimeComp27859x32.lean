import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 107, 19, 3, 5, 9953411407514654, 3, 7, 11, 3, 3060335078778718, 59, 3, 3951670986160710, 5, 3, 269, 850277243248881, 3, 5, 271, 3, 3667049080254678, 17, 3, 37, 41, 3, 7, 5, 3, 347]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27859 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27859 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 222873≤d) (hi : d<223129) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27859+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
