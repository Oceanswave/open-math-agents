import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 12632325877134603, 26418077688996228, 3, 7, 23, 3, 13, 5, 3, 46559495247238864, 7, 3, 5, 34773875445793430, 3, 32425242935283027, 11, 3, 12416899836262395, 13, 3, 8175149110243737, 5, 3, 7, 9928668620157362, 3, 5, 97, 3, 163, 7, 3, 127, 47404135837794421, 3, 73, 5, 3, 503, 27693918238413229, 3, 5, 229, 3, 7, 487, 3, 53, 11, 3, 29, 5, 3, 43, 26667660137005986, 3, 5, 13, 3, 11, 17, 3, 151, 593, 3, 7, 5, 3, 19, 28733817186105176, 3, 5, 7, 3, 11595252782373578, 59, 3, 17, 15961731580595127, 3, 31, 5, 3, 13, 389, 3, 5, 19, 3, 41, 16884182873129920, 3, 11, 7, 3, 23, 5, 3, 28866668954698633, 29585950070849051, 3, 5, 4116402510810278, 3, 251, 40929928718202293, 3, 7, 29, 3, 541, 5, 3, 157, 7, 3, 5, 12554478993521520, 3, 33143128351275920, 37, 3, 13, 443, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45670 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45670 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 365361≤d) (hi : d<366385) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45670+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
