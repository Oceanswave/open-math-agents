import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 3245021663378408, 13, 3, 367, 191, 3, 11, 5, 3, 502474078570724, 7829460346695129, 3, 5, 47, 3, 17, 7384217766328379, 3, 845465171048801, 7, 3, 1001522157159138, 5, 3, 19, 10076108668838784, 3, 5, 11, 3, 197]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27475 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27475 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 219801≤d) (hi : d<220057) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27475+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
