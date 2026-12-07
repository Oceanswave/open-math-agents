import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [64423281783799092, 3, 5, 11, 3, 197, 17, 3, 105226222727348836, 73, 3, 7, 5, 3, 11, 18326001237230207, 3, 5, 7, 3, 65977325994374611, 23, 3, 13, 79, 3, 179, 5, 3, 331, 103, 3, 5, 241, 3, 90215238414416564, 11, 3, 43, 7, 3, 19, 5, 3, 23, 109097488039103132, 3, 5, 353, 3, 26235730930820556, 67, 3, 7, 47, 3, 61, 5, 3, 61030585458670510, 7, 3, 5, 192854598526833, 3, 77632301777154969, 157, 3, 31, 11, 3, 29, 5, 3, 7, 13, 3, 5, 59, 3, 11, 7, 3, 47570522337805457, 647, 3, 86246041290341647, 5, 3, 40718010540412084, 23, 3, 5, 167, 3, 7, 283, 3, 19, 31, 3, 13, 5, 3, 34170417317265032, 37, 3, 5, 17, 3, 109015119829296552, 98868963416692773, 3, 11, 13, 3, 7, 5, 3, 47138110292022586, 55659336449628998, 3, 5, 7, 3, 17, 463, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 60006 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp60006 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 480049≤d) (hi : d<481073) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<60006+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
