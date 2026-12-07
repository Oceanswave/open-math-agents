import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5, 14660676923620592, 3, 2762300051473919, 2063654185461699, 3, 13, 14647719949148677, 3, 11, 5, 3, 7, 8545007549587112, 3, 5, 17, 3, 8440341975161984, 7, 3, 23, 11275163906231442, 3, 433, 5, 3, 79, 239, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30771 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30771 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 246169≤d) (hi : d<246425) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30771+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
