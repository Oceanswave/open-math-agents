import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 139, 5, 3, 4724622030450766, 107, 3, 5, 1730030437179120, 3, 7, 1298667438544465, 3, 109, 1941084162617679, 3, 23, 5, 3, 3846522402321313, 3238231640989686, 3, 5, 3506835383486301, 3, 13, 3412931394413038, 3, 29, 2052376933697652, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22291 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22291 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 178329≤d) (hi : d<178585) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22291+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
