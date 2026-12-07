import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [71, 3, 19, 5, 3, 37, 7, 3, 5, 73, 3, 41, 4589131297066820, 3, 2060978472678744, 3460430451386156, 3, 227, 5, 3, 7, 11, 3, 5, 5049540815349372, 3, 43, 7, 3, 47, 167, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22995 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22995 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 183961≤d) (hi : d<184217) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22995+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
