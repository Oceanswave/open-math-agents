import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 31, 113, 3, 16749153119738832, 13, 3, 19, 5, 3, 41, 58361438369939841, 3, 5, 11, 3, 29, 17, 3, 15594199467304592, 7, 3, 34306297959237376, 5, 3, 11, 19, 3, 5, 653, 3, 13, 31, 3, 7, 37, 3, 36086729188189833, 5, 3, 353, 7, 3, 5, 13, 3, 68607777244518750, 11, 3, 61579696336048970, 47, 3, 97, 5, 3, 7, 157, 3, 5, 43, 3, 79555794992572630, 7, 3, 19, 103, 3, 70578198949261872, 5, 3, 13, 127, 3, 5, 29, 3, 7, 23, 3, 431, 11, 3, 283, 5, 3, 17, 191, 3, 5, 503, 3, 11, 41, 3, 31, 107, 3, 7, 5, 3, 23, 677, 3, 5, 7, 3, 131, 20833515918622262, 3, 13, 73321819158114962, 3, 373, 5, 3, 113, 17475610000861800, 3, 5, 17, 3, 19, 13, 3, 11, 7, 3, 61]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57190 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57190 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 457521≤d) (hi : d<458545) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57190+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
