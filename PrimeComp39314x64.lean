import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [721623042750007, 409, 3, 37, 5, 3, 13, 14310063266527695, 3, 5, 41, 3, 197, 23, 3, 11, 2838244922212182, 3, 7, 5, 3, 31, 137, 3, 5, 7, 3, 347, 29, 3, 163, 3594035194788148, 3, 20804404592054995, 5, 3, 23, 11, 3, 5, 37, 3, 19, 17, 3, 13, 7, 3, 11, 5, 3, 41, 31, 3, 5, 27647382984699456, 3, 29, 13, 3, 7, 19, 3, 199]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39314 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39314 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 314513≤d) (hi : d<315025) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39314+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
