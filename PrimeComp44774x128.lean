import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 6249643079543739, 3, 41, 5, 3, 13, 67, 3, 5, 7706363711473173, 3, 38957078099323367, 20612397069665855, 3, 42926424346238552, 19, 3, 7, 5, 3, 223, 11, 3, 5, 7, 3, 23, 1169372760208066, 3, 227, 23594946477992414, 3, 11, 5, 3, 139, 211, 3, 5, 17, 3, 137, 179, 3, 13, 7, 3, 31, 5, 3, 38715031219354511, 97, 3, 5, 11, 3, 17, 13, 3, 7, 33997363483182830, 3, 44524990865080653, 5, 3, 11, 7, 3, 5, 12765104657313275, 3, 32449622292100239, 19, 3, 3178721373147263, 599, 3, 29, 5, 3, 7, 241, 3, 5, 41, 3, 191, 7, 3, 379, 17, 3, 37, 5, 3, 23, 13, 3, 5, 9024185620615389, 3, 7, 7458417545356821, 3, 47, 8859917302416953, 3, 17, 5, 3, 19, 163, 3, 5, 421, 3, 36141806241515863, 8743150224900060, 3, 19514057567963060, 11, 3, 7, 5, 3, 41, 96249644205327]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44774 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44774 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 358193≤d) (hi : d<359217) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44774+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
