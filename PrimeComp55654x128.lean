import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 71, 7, 3, 5, 59, 3, 13, 39002428040188050, 3, 11, 60167621008584350, 3, 491, 5, 3, 7, 37, 3, 5, 13, 3, 157, 7, 3, 40251027808494366, 23, 3, 307, 5, 3, 79, 11, 3, 5, 47, 3, 7, 76352158542603499, 3, 17, 199, 3, 11, 5, 3, 13, 43, 3, 5, 60841380914292633, 3, 2163153584234407, 85953152529745597, 3, 349, 103, 3, 7, 5, 3, 19, 233, 3, 5, 7, 3, 34396577033707710, 223, 3, 41, 89, 3, 29, 5, 3, 11, 61, 3, 5, 19, 3, 47, 127, 3, 13, 7, 3, 25349039504188667, 5, 3, 17, 82434082083916765, 3, 5, 23, 3, 47541459711591177, 11, 3, 7, 77898955200484855, 3, 167, 5, 3, 40503286157671036, 7, 3, 5, 79, 3, 41975648731703115, 109, 3, 67, 503, 3, 19, 5, 3, 7, 137, 3, 5, 17, 3, 73]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55654 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55654 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 445233≤d) (hi : d<446257) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55654+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
