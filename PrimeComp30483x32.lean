import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 11, 10854779709408622, 3, 5, 149, 3, 7, 83, 3, 5678070912303157, 23, 3, 29, 5, 3, 17, 13347710454194147, 3, 5, 7714302834727895, 3, 13, 11, 3, 41, 67, 3, 7, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30483 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30483 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 243865≤d) (hi : d<244121) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30483+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
