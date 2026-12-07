import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 29, 3, 5, 31, 3, 3871423009852222, 7, 3, 5608638743001546, 11, 3, 1014665830837549, 5, 3, 197, 8335729625866332, 3, 5, 870328648026943, 3, 7, 37, 3, 1133259895587202, 47, 3, 5957533416431209, 5, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26899 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26899 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 215193≤d) (hi : d<215449) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26899+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
