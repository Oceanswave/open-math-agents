import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 1027523189720235, 7, 3, 5034344765122551, 5, 3, 7221577287950548, 257, 3, 5, 151, 3, 107, 23, 3, 7, 19, 3, 11451160209671170, 5, 3, 3445535306345656, 7, 3, 5, 3742859840253170, 3, 43, 5627725834240602, 3, 11, 59, 3, 15526103689027507, 5, 3, 7, 13, 3, 5, 8149459053586268, 3, 173, 7, 3, 15088243094999562, 29, 3, 7044535651010026, 5, 3, 31, 11, 3, 5, 2294251289098409, 3, 7, 47, 3, 2445357168958419, 97, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31378 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31378 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 251025≤d) (hi : d<251537) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31378+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
