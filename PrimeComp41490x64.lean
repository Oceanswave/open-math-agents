import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [18511448119731571, 3, 5645920966339121, 5, 3, 7, 11, 3, 5, 17, 3, 35696726959916629, 7, 3, 13, 31, 3, 11, 5, 3, 22240092983610969, 43, 3, 5, 11707917876164320, 3, 7, 13, 3, 193, 17244138044118061, 3, 19, 5, 3, 5562981475501370, 71, 3, 5, 11, 3, 83, 53, 3, 21822633985515003, 23, 3, 7, 5, 3, 11, 19, 3, 5, 7, 3, 29, 509, 3, 19077301053779376, 17, 3, 17447933096085812, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41490 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41490 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 331921≤d) (hi : d<332433) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41490+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
