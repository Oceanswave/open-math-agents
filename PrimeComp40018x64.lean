import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 10606338966006600, 17, 3, 11, 5, 3, 7, 14180540243868163, 3, 5, 431, 3, 293, 7, 3, 25088510634330027, 13, 3, 17, 5, 3, 19, 4352136687094091, 3, 5, 11, 3, 7, 3086244976378731, 3, 43, 9704468198246919, 3, 11375568210655913, 5, 3, 11, 12382839946087100, 3, 5, 19, 3, 13, 41, 3, 10431549988294202, 12003366323887680, 3, 7, 5, 3, 892417490451900, 17, 3, 5, 7, 3, 22009413337831512, 11, 3, 31, 311, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40018 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40018 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 320145≤d) (hi : d<320657) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40018+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
