import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 7818291084583475, 3, 9513137347370107, 131, 3, 9230510507146546, 5, 3, 11, 13, 3, 5, 11516279988208356, 3, 19, 17, 3, 71, 5050702225477658, 3, 7, 5, 3, 6237496054988949, 6440020969389321, 3, 5, 7, 3, 367, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29651 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29651 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 237209≤d) (hi : d<237465) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29651+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
