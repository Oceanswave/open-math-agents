import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 3, 7, 223, 3, 11, 17, 3, 509, 5, 3, 23, 97, 3, 5, 7712884946677725, 3, 1288235714213401, 461, 3, 19, 10753534326219327, 3, 7, 5, 3, 3986406305408793, 11, 3, 5, 7, 3, 27973297473746403, 5465065398011235, 3, 15037480741516117, 20172536761377641, 3, 11, 5, 3, 29984732597282088, 19207169065060787, 3, 5, 10536188537871396, 3, 53, 547, 3, 15588327938254146, 7, 3, 13, 5, 3, 951816474430630, 17, 3, 5, 11, 3, 31, 167]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38994 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38994 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 311953≤d) (hi : d<312465) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38994+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
