import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 53, 3, 5, 25641012029009125, 3, 13, 7, 3, 18308974341746433, 17, 3, 43, 5, 3, 20669333927779243, 151, 3, 5, 11, 3, 7, 26998541658907739, 3, 5724993548048534, 23, 3, 17, 5, 3, 11, 67, 3, 5, 6714312583966905, 3, 24110054000486576, 79, 3, 31, 367, 3, 7, 5, 3, 13, 181, 3, 5, 7, 3, 41, 11, 3, 53, 43, 3, 449, 5, 3, 233, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37714 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37714 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 301713≤d) (hi : d<302225) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37714+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
