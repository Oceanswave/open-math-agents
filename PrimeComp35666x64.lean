import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 13, 3, 67, 19, 3, 19292670261812560, 5, 3, 41, 269, 3, 5, 1825419290068287, 3, 131, 3244132734676350, 3, 8819860371496898, 7, 3, 17264383295045831, 5, 3, 4243848875842658, 37, 3, 5, 7134472305069939, 3, 11357639310043807, 353, 3, 7, 89, 3, 17, 5, 3, 9391231203664501, 7, 3, 5, 16580851271362701, 3, 109, 5582495294231424, 3, 47, 20798930168682708, 3, 29, 5, 3, 7, 11, 3, 5, 227, 3, 311, 7, 3, 193]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35666 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35666 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 285329≤d) (hi : d<285841) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35666+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
