import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [37, 7, 3, 19, 29, 3, 11, 5, 3, 73, 3084944674547823, 3, 5, 5916642690477046, 3, 7, 4617862625417374, 3, 17, 139, 3, 7369890839280165, 5, 3, 2451563482410741, 109, 3, 5, 11, 3, 5853312860484904, 137]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25331 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25331 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 202649≤d) (hi : d<202905) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25331+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
