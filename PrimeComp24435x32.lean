import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 4084532654339199, 5, 3, 43, 19, 3, 5, 283, 3, 11, 257, 3, 1745905774445230, 7, 3, 199, 5, 3, 31, 97, 3, 5, 419, 3, 13, 6383352991187952, 3, 7, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24435 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24435 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 195481≤d) (hi : d<195737) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24435+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
