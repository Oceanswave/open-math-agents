import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [79, 4190888602556942, 3, 7, 13, 3, 17, 5, 3, 31, 7, 3, 5, 47, 3, 421, 5577748414849702, 3, 11, 107, 3, 23, 5, 3, 7, 463, 3, 5, 269, 3, 13, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26771 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26771 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 214169≤d) (hi : d<214425) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26771+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
