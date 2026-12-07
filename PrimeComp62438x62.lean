import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 19, 23, 3, 59, 607, 3, 13, 5, 3, 84842728212373540, 11, 3, 5, 100966061651606721, 3, 7944690732079578, 47, 3, 24890871239043588, 7, 3, 11, 5, 3, 23, 121164981336664411, 3, 5, 67, 3, 71, 311, 3, 7, 22623270049165915, 3, 17, 5, 3, 97, 7, 3, 5, 11, 3, 13, 88353294071013772, 3, 41, 163, 3, 31, 5, 3, 7, 86945645000390215, 3, 5, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 62438 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp62438 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 499505≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<62438+62
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
