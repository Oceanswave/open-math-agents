import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 2165992396215002, 835898658296101, 3, 5, 170466259555896, 3, 11, 17, 3, 7, 8098294724895231, 3, 107, 5, 3, 13, 7, 3, 5, 47, 3, 14695604629939735, 14807450580851896, 3, 17, 7116165399965329, 3, 53, 5, 3, 7, 97, 3, 5, 127, 3, 307, 7, 3, 11, 31, 3, 10387486723654391, 5, 3, 229, 10815501581663719, 3, 5, 11126452137790709, 3, 7, 389, 3, 13, 8728242716362695, 3, 239, 5, 3, 23, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31698 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31698 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 253585≤d) (hi : d<254097) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31698+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
