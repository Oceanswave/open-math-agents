import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 19, 5, 3, 37, 337, 3, 5, 68325057915792767, 3, 7, 18402811777105501, 3, 53136317525249746, 23, 3, 13, 5, 3, 67279987295180917, 19, 3, 5, 29, 3, 59, 17, 3, 1845909015041831, 13, 3, 7, 5, 3, 51762736566565768, 163, 3, 5, 7, 3, 263, 37, 3, 11, 1146343623236982, 3, 109, 5, 3, 31, 293, 3, 5, 31329647472756065, 3, 13, 83489164759684453, 3, 19, 7, 3, 197, 5, 3, 569, 11, 3, 5, 13, 3, 239, 47, 3, 7, 50901956525893565, 3, 11, 5, 3, 72154446168789006, 7, 3, 5, 23, 3, 5402461412316363, 107, 3, 13157595246097642, 97, 3, 317, 5, 3, 7, 42301892766766099, 3, 5, 11, 3, 45211845638468813, 7, 3, 157, 39027115533054706, 3, 23, 5, 3, 11, 29, 3, 5, 61466964542633182, 3, 7, 49029863204544761, 3, 47, 23535018036418021, 3, 21404447373267430, 5, 3, 43, 83684729819971121, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54630 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54630 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 437041≤d) (hi : d<438065) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54630+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
