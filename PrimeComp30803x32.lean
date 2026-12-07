import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 11, 3, 7, 37, 3, 14474221036523050, 31, 3, 6337512090385934, 5, 3, 11, 29, 3, 5, 373, 3, 13087151058329272, 3864574971050781, 3, 83, 19, 3, 7, 5, 3, 9861210786637236, 13, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30803 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30803 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 246425≤d) (hi : d<246681) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30803+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
