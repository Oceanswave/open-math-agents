import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7579868923894000, 3, 11, 5, 3, 7, 13, 3, 5, 79, 3, 71, 7, 3, 19, 7573659439612159, 3, 8269639697004496, 5, 3, 5473346089528084, 29, 3, 5, 11, 3, 7, 2261582759670540, 3, 23, 6872950324862599, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27315 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27315 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 218521≤d) (hi : d<218777) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27315+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
