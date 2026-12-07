import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 337, 13, 3, 5, 7024312419108399, 3, 1202482369617478, 29, 3, 7, 1942496592329183, 3, 17, 5, 3, 5318863980406661, 7, 3, 5, 43, 3, 7593545416457959, 2395445058680282, 3, 7606049321179089, 6931380709246814, 3, 11, 5, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24979 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24979 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 199833≤d) (hi : d<200089) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24979+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
