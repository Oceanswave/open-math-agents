import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4867309653456232, 23, 3, 7, 5, 3, 107, 13, 3, 5, 7, 3, 43, 137, 3, 1766639203817124, 37, 3, 31, 5, 3, 17, 9149470745545954, 3, 5, 11, 3, 33876904934477, 419, 3, 269, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29459 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29459 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 235673≤d) (hi : d<235929) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29459+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
