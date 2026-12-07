import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 31, 6290635412571190, 3, 5, 11, 3, 14363938892791042, 127, 3, 7, 383, 3, 19, 5, 3, 11, 7, 3, 5, 4872670298205888, 3, 5063724802176612, 13, 3, 11795835739037499, 29, 3, 37, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30963 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30963 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 247705≤d) (hi : d<247961) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30963+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
