import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 101, 3, 17, 6362275675295163, 3, 7, 5, 3, 43, 29, 3, 5, 7, 3, 109, 10244530997266617, 3, 11, 6974633486368015, 3, 20282087536766251, 5, 3, 22843798033377882, 37, 3, 5, 47, 3, 19, 4054506022655400, 3, 271, 7, 3, 9600185227058014, 5, 3, 13, 11, 3, 5, 5850901187958339, 3, 103, 25982215428808017, 3, 7, 19, 3, 11, 5, 3, 17, 7, 3, 5, 6526618974830759, 3, 89, 2029382299070090, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37330 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37330 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 298641≤d) (hi : d<299153) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37330+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
