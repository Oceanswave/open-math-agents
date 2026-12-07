import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5972358624458671, 31, 3, 5, 5224866222213476, 3, 73, 167, 3, 5371157641318802, 7, 3, 13, 5, 3, 59, 37, 3, 5, 11, 3, 89, 19, 3, 7, 13, 3, 2499915692822186, 5, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24019 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24019 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 192153≤d) (hi : d<192409) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24019+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
