import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [383, 7, 3, 5, 23, 3, 4891588657449404, 43, 3, 11, 4430555850744371, 3, 59, 5, 3, 7, 4050334322448528, 3, 5, 29, 3, 5634682491278983, 7, 3, 19, 61, 3, 23, 5, 3, 5794807261567349, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23315 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23315 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 186521≤d) (hi : d<186777) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23315+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
