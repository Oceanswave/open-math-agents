import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 11, 3, 5, 19, 3, 11080379404657650, 7, 3, 41, 43, 3, 11, 5, 3, 113, 807341679987141, 3, 5, 61, 3, 7, 23, 3, 97, 12491152958172768, 3, 47, 5, 3, 127, 31213868294495208, 3, 5, 11, 3, 22703617776200241, 17, 3, 107, 211, 3, 7, 5, 3, 11, 13, 3, 5, 7, 3, 311, 10081511583811199, 3, 17, 461, 3, 131, 5, 3, 6614603389716124, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40338 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40338 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 322705≤d) (hi : d<323217) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40338+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
