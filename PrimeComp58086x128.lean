import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [47, 3, 5, 163, 3, 17, 7, 3, 98648214492940684, 11, 3, 5357853500499334, 5, 3, 93536728845399556, 56509716725243124, 3, 5, 211, 3, 7, 16843073519488515, 3, 19, 61, 3, 56936006957427875, 5, 3, 97, 151, 3, 5, 27605534448043813, 3, 31, 491, 3, 20920968115861194, 17, 3, 7, 5, 3, 36788431782830027, 13, 3, 5, 7, 3, 73870260947153320, 59, 3, 11, 71, 3, 17, 5, 3, 77025859806122558, 42324299933741647, 3, 5, 647, 3, 94634941237686466, 31, 3, 139, 7, 3, 13, 5, 3, 68163945038858836, 11, 3, 5, 23, 3, 19, 45362429119124572, 3, 7, 13, 3, 11, 5, 3, 223, 7, 3, 5, 21558911971206316, 3, 67, 103, 3, 41, 19, 3, 23, 5, 3, 7, 52568703867681592, 3, 5, 11, 3, 13, 7, 3, 443, 563, 3, 281, 5, 3, 11, 26778164150698495, 3, 5, 13, 3, 7, 97, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 58086 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp58086 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 464689≤d) (hi : d<465713) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<58086+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
