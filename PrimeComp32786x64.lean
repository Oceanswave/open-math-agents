import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [73, 7, 3, 678554559418835, 11710712671714383, 3, 15501358468705955, 5, 3, 11, 2077291907703584, 3, 5, 131, 3, 7, 397, 3, 7399415452339917, 37, 3, 13, 5, 3, 199, 12280339422618924, 3, 5, 2978771498404532, 3, 83, 11, 3, 11215149835934751, 13, 3, 7, 5, 3, 31, 59, 3, 5, 7, 3, 10429425673489010, 10024651282740134, 3, 193, 14047131387679955, 3, 14176070597487905, 5, 3, 53, 23, 3, 5, 103, 3, 13, 47, 3, 317]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32786 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32786 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 262289≤d) (hi : d<262801) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32786+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
