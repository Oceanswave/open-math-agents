import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 317, 23, 3, 5, 7, 3, 3274379381121425, 12400256850733354, 3, 2930518352483526, 11, 3, 8824525406660658, 5, 3, 383, 137, 3, 5, 11466321242484683, 3, 11, 127, 3, 23, 7, 3, 17, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29043 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29043 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 232345≤d) (hi : d<232601) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29043+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
