import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 23, 367, 3, 19, 9358303743642067, 3, 4465342758888009, 5, 3, 7, 17, 3, 5, 293, 3, 6242966102391697, 7, 3, 313, 29, 3, 211, 5, 3, 389, 83, 3, 5, 113, 3, 7, 311, 3, 13, 19572407688938378, 3, 14529132844778761, 5, 3, 7006977371304738, 3900687512955148, 3, 5, 107, 3, 12693330918448971, 13, 3, 29, 11, 3, 7, 5, 3, 8021975704502352, 19009431912619076, 3, 5, 7, 3, 11, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34450 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34450 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 275601≤d) (hi : d<276113) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34450+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
