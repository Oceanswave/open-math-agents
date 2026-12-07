import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [41, 3, 163, 3589026318297520, 3, 29, 5, 3, 11, 1543547959057100, 3, 5, 3688726606723066, 3, 1399615937741422, 61, 3, 2884530480531094, 7, 3, 43, 5, 3, 5533720152913450, 13, 3, 5, 31, 3, 19, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22227 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22227 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 177817≤d) (hi : d<178073) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22227+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
