import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [1080781350302993, 5, 3, 3582948360996208, 7, 3, 5, 13, 3, 5806387364608909, 4874372197098924, 3, 11, 37, 3, 17, 5, 3, 7, 31, 3, 5, 5997501764362854, 3, 5399898330706575, 7, 3, 29, 127, 3, 2087378624997683, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24467 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24467 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 195737≤d) (hi : d<195993) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24467+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
