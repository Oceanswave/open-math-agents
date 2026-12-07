import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 18116309687800, 5, 3, 4181374504627763, 167, 3, 5, 229, 3, 41, 5935073185421242, 3, 5897892632067112, 7, 3, 31, 5, 3, 37, 11150327462009205, 3, 5, 29, 3, 13, 11697995544660192, 3, 7, 11, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28531 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28531 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 228249≤d) (hi : d<228505) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28531+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
