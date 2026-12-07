import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 5, 3, 3163230372512049, 13, 3, 5, 961108750943490, 3, 7, 17, 3, 149, 4550411907909579, 3, 5437886920066925, 5, 3, 107, 2249527407062606, 3, 5, 11, 3, 5812313115324791, 1920912315572796, 3, 17, 5293434532572006, 3, 7, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23027 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23027 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 184217≤d) (hi : d<184473) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23027+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
