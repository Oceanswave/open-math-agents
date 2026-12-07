import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [131, 851922528017353, 3, 23, 2027550919333453, 3, 7, 5, 3, 263, 107, 3, 5, 7, 3, 3974216506203479, 11, 3, 19, 77136607115329, 3, 69221104252846, 5, 3, 13, 293, 3, 5, 3656549744145550, 3, 17, 211]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23891 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23891 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 191129≤d) (hi : d<191385) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23891+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
