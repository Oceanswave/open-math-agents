import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 359, 5, 3, 131, 61, 3, 5, 35980084105787782, 3, 199, 13, 3, 7, 54385131366706920, 3, 45923433018037905, 5, 3, 293, 7, 3, 5, 7632998841247893, 3, 43, 80529656114297214, 3, 17, 58076085470032811, 3, 11, 5, 3, 7, 2690636225555799, 3, 5, 23, 3, 29, 7, 3, 78249211188108907, 63782708030424247, 3, 21914361991169944, 5, 3, 37, 13, 3, 5, 11, 3, 7, 19, 3, 79, 11257548553800466, 3, 23, 5, 3, 11, 15816480305833927, 3, 5, 43, 3, 269, 101, 3, 99237641667516266, 53, 3, 7, 5, 3, 17, 383, 3, 5, 7, 3, 47, 11, 3, 18526684421070063, 13, 3, 431, 5, 3, 19, 71, 3, 5, 29, 3, 139, 76581750418150173, 3, 101555349881383803, 7, 3, 251, 5, 3, 11980988629597128, 661, 3, 5, 17, 3, 13, 37421761248243211, 3, 7, 11, 3, 11915199144126226, 5, 3, 102205888611267990, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 58470 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp58470 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 467761≤d) (hi : d<468785) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<58470+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
