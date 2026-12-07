import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 7, 3, 47, 5816476842230922, 3, 5148556139962549, 5, 3, 23, 11, 3, 5, 2325552342036692, 3, 7, 109, 3, 29, 19, 3, 11, 5, 3, 3299965690130007, 8872750818632071, 3, 5, 13, 3, 241]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27955 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27955 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 223641≤d) (hi : d<223897) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27955+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
