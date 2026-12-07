import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5, 11, 3, 16018649845226509, 24440507740800415, 3, 27655669708407858, 17, 3, 149, 5, 3, 7, 13, 3, 5, 37, 3, 23, 7, 3, 157, 31, 3, 17, 5, 3, 4951661824241089, 5519781636308997, 3, 5, 349, 3, 7, 11, 3, 443, 17762264157756655, 3, 13, 5, 3, 211, 19249849557692284, 3, 5, 25586786774201900, 3, 8218971795951997, 139, 3, 373, 13, 3, 7, 5, 3, 61, 17, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38226 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38226 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 305809≤d) (hi : d<306321) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38226+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
