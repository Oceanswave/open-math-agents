import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 269, 5, 3, 47, 59, 3, 5, 31660286064908227, 3, 8995004451942030, 37, 3, 23, 19, 3, 7, 5, 3, 9571970493550153, 2893774100865385, 3, 5, 7, 3, 163, 9643518503240682, 3, 11, 13, 3, 20470835426100580, 5, 3, 2200631084119432, 29, 3, 5, 11152015301724156, 3, 8525304237451494, 19165311479703475, 3, 7333857081262357, 7, 3, 4956996349588646, 5, 3, 17614049475385587, 11, 3, 5, 239, 3, 13, 14752296885347234, 3, 7, 23, 3, 11, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40786 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40786 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 326289≤d) (hi : d<326801) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40786+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
