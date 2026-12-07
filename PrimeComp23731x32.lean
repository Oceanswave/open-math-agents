import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 373, 5, 3, 5251026301666413, 7, 3, 5, 6431548212519542, 3, 3261434674902303, 11, 3, 41, 4301756696131541, 3, 1368384244161956, 5, 3, 7, 17, 3, 5, 307, 3, 23, 7, 3, 13, 131, 3, 6728585517606408]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23731 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23731 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 189849≤d) (hi : d<190105) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23731+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
