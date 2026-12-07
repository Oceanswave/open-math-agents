import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 13, 3, 173, 4604600837759438, 3, 29, 7, 3, 431, 5, 3, 23, 3540042349587176, 3, 5, 1439434684987967, 3, 19, 1965980441100536, 3, 7, 11, 3, 103, 5, 3, 13, 7, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26227 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26227 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 209817≤d) (hi : d<210073) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26227+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
