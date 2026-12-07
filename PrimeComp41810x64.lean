import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 23, 3, 5, 12182680124299300, 3, 13, 7, 3, 97, 24786512591104087, 3, 17, 5, 3, 41, 11, 3, 5, 13, 3, 7, 379, 3, 23, 24854510115528212, 3, 11, 5, 3, 6325500931373929, 89, 3, 5, 6274123423136650, 3, 31, 25609340613469166, 3, 23503490236101421, 53, 3, 7, 5, 3, 13, 17, 3, 5, 7, 3, 14577364161768655, 11408445799114410, 3, 19, 29, 3, 307, 5, 3, 11, 47, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41810 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41810 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 334481≤d) (hi : d<334993) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41810+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
