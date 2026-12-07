import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [271, 3, 3291234754400527, 13, 3, 7, 5, 3, 17, 1644174034856383, 3, 5, 7, 3, 31, 6401096869641017, 3, 11, 7156706655985846, 3, 269, 5, 3, 19, 199, 3, 5, 971778488741710, 3, 13, 2522888177734037, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24627 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24627 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 197017≤d) (hi : d<197273) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24627+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
