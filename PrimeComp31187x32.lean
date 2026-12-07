import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5956625095566858, 5, 3, 14682539268800525, 7, 3, 5, 163, 3, 103, 17, 3, 3177023028238277, 11, 3, 47, 5, 3, 7, 41, 3, 5, 61, 3, 11, 7, 3, 17, 8326939654788595, 3, 7630894521748772, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31187 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31187 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 249497≤d) (hi : d<249753) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31187+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
