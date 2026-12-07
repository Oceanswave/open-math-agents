import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [313, 5, 3, 11, 41, 3, 5, 13, 3, 349, 23, 3, 7, 53, 3, 17, 5, 3, 32748285893761794, 7, 3, 5, 704274268252371, 3, 19, 11, 3, 101, 79, 3, 47, 5, 3, 7, 347, 3, 5, 8661697978423817, 3, 43, 7, 3, 103, 19, 3, 41, 5, 3, 28689993883473686, 17, 3, 5, 34615085868468017, 3, 7, 7680315492052104, 3, 197, 11, 3, 31, 5, 3, 499]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41042 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41042 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 328337≤d) (hi : d<328849) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41042+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
