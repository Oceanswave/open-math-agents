import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [31, 3, 5, 7, 3, 1591766938151117, 19, 3, 23, 241, 3, 13, 5, 3, 55746532157591650, 503, 3, 5, 40475870918513755, 3, 17, 11, 3, 137, 7, 3, 509, 5, 3, 37079954467446048, 9344074360067009, 3, 5, 47, 3, 73775242457129392, 43, 3, 7, 659, 3, 1191407208567528, 5, 3, 19, 7, 3, 5, 24203212870248023, 3, 13, 63929988432753744, 3, 337, 11, 3, 37, 5, 3, 7, 29, 3, 5, 13, 3, 11, 7, 3, 389, 55282900978481578, 3, 17, 5, 3, 57520561211419616, 73, 3, 5, 25762004294669503, 3, 7, 613, 3, 149, 41, 3, 97, 5, 3, 13, 47556141883354869, 3, 5, 31, 3, 151, 79, 3, 11, 10805411559721867, 3, 7, 5, 3, 109, 17, 3, 5, 7, 3, 10214939431782831, 35596067051582167, 3, 57056884485746487, 59041722089783078, 3, 67, 5, 3, 42600718726429031, 11, 3, 5, 23, 3, 41, 28738225781955134, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54246 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54246 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 433969≤d) (hi : d<434993) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54246+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
