import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4101059170479090, 5, 3, 59, 73, 3, 5, 11453634043831975, 3, 19, 71, 3, 7, 9378078113763112, 3, 23, 5, 3, 17, 7, 3, 5, 8740282847242067, 3, 5642237132369141, 31, 3, 11, 19, 3, 1873237404515624, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30227 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30227 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 241817≤d) (hi : d<242073) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30227+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
