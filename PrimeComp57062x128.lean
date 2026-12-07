import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [227, 5, 3, 13, 86510106860457426, 3, 5, 55379434481899194, 3, 17, 11, 3, 563, 59, 3, 7, 5, 3, 23603036169193929, 42463124260054513, 3, 5, 7, 3, 257, 29649708239666445, 3, 157, 29, 3, 25230906267024816, 5, 3, 73, 31106069203017307, 3, 5, 47, 3, 22775151565630073, 19, 3, 13, 7, 3, 79, 5, 3, 27315928573158880, 163, 3, 5, 37, 3, 11, 13, 3, 7, 43, 3, 17, 5, 3, 65436466051249223, 7, 3, 5, 23, 3, 12450935330075000, 82932539957454872, 3, 59, 83, 3, 46794928309922354, 5, 3, 7, 419, 3, 5, 79062001239651442, 3, 47, 7, 3, 11, 25706498881103478, 3, 23, 5, 3, 94261897433870002, 13, 3, 5, 19, 3, 7, 557, 3, 229, 131, 3, 53, 5, 3, 601, 11, 3, 5, 45927835911911643, 3, 67, 29, 3, 68264298736580221, 619, 3, 7, 5, 3, 311, 79, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57062 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57062 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 456497≤d) (hi : d<457521) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57062+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
