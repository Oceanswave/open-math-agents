import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2719708998477093, 17, 3, 1116679588414655, 5, 3, 71, 61, 3, 5, 11, 3, 29, 2369015376326750, 3, 4752157466943298, 7, 3, 17, 5, 3, 11, 109, 3, 5, 53, 3, 347, 680843488237397, 3, 7, 229]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23699 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23699 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 189593≤d) (hi : d<189849) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23699+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
