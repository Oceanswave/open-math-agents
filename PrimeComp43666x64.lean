import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 27324745224545341, 5, 3, 41, 11459176264979311, 3, 5, 11, 3, 12412258246982745, 79, 3, 7, 223, 3, 59, 5, 3, 11, 7, 3, 5, 83, 3, 33744752053229821, 17, 3, 9388902704658178, 101, 3, 23, 5, 3, 7, 13, 3, 5, 43, 3, 31, 7, 3, 17, 89, 3, 6637371047188091, 5, 3, 191, 10798648450677875, 3, 5, 3445912028053130, 3, 7, 257, 3, 11486328578899885, 38468561139911206, 3, 13, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43666 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43666 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 349329≤d) (hi : d<349841) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43666+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
