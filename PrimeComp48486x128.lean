import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 5, 45632013427855439, 3, 113, 11, 3, 31122419342579542, 7, 3, 9779327650378904, 5, 3, 103, 56273868925058197, 3, 5, 23, 3, 29, 57633831271738868, 3, 7, 29748529311726800, 3, 97, 5, 3, 137, 7, 3, 5, 131, 3, 41161698673016836, 23734999702903458, 3, 13, 11, 3, 23, 5, 3, 7, 199, 3, 5, 37672670628509756, 3, 11, 7, 3, 33341711813296137, 577, 3, 31, 5, 3, 47, 21640450973295491, 3, 5, 41, 3, 7, 19, 3, 17, 71, 3, 463, 5, 3, 33483767992931985, 24739720252852622, 3, 5, 29, 3, 27723361402205201, 37, 3, 11, 337, 3, 7, 5, 3, 79, 13, 3, 5, 7, 3, 53, 46175878473993265, 3, 17124116051213939, 197, 3, 45378904566391935, 5, 3, 19, 11, 3, 5, 61, 3, 23, 1522856757594916, 3, 56811716203269926, 7, 3, 11, 5, 3, 17, 43, 3, 5, 19, 3, 157, 37002498454763975, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48486 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48486 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 387889≤d) (hi : d<388913) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48486+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
