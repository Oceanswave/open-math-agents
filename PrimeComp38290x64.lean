import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 1921971984307548, 19, 3, 83, 11, 3, 12932536632800099, 5, 3, 347, 131, 3, 5, 181, 3, 11, 28722824253663654, 3, 945884799050612, 7, 3, 31, 5, 3, 23, 4411620678694485, 3, 5, 13, 3, 113, 25013995340572622, 3, 7, 257, 3, 29, 5, 3, 19, 7, 3, 5, 73, 3, 22564224792614509, 17, 3, 11, 41, 3, 101, 5, 3, 7, 47, 3, 5, 19, 3, 20094933260451090, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38290 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38290 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 306321≤d) (hi : d<306833) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38290+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
