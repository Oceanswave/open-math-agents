import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [21853761906089223, 43, 3, 7, 631, 3, 13, 5, 3, 491, 7, 3, 5, 11, 3, 26995676528696377, 29, 3, 41899709368878901, 13, 3, 19, 5, 3, 7, 379, 3, 5, 14917469898007757, 3, 53100193637835624, 7, 3, 37002959261478191, 53, 3, 51511853387689211, 5, 3, 40329331743664396, 19, 3, 5, 47573907553723094, 3, 7, 11, 3, 47, 23, 3, 353, 5, 3, 41, 49815103193853798, 3, 5, 13, 3, 25340862999184958, 191, 3, 17, 271, 3, 7, 5, 3, 10168101385857621, 229, 3, 5, 7, 3, 1079984632146629, 373, 3, 19, 11, 3, 113, 5, 3, 13, 89, 3, 5, 48540387409637557, 3, 11, 58083941887368600, 3, 149, 7, 3, 37, 5, 3, 27073445081359746, 367, 3, 5, 29, 3, 56550676487882039, 61494195164826609, 3, 7, 31, 3, 59, 5, 3, 17, 7, 3, 5, 23, 3, 593, 2540785475005283, 3, 11, 257, 3, 43256948835155565, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 49766 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp49766 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 398129≤d) (hi : d<399153) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<49766+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
