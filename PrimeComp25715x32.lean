import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [170696965532307, 419, 3, 5, 61, 3, 149, 11, 3, 7, 131, 3, 7924118570278440, 5, 3, 43, 7, 3, 5, 23, 3, 227, 103, 3, 7985947430254221, 17, 3, 8541306909359119, 5, 3, 7, 59]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25715 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25715 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 205721≤d) (hi : d<205977) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25715+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
