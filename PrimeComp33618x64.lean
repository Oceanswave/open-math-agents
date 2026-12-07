import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 15529594072675348, 3, 5, 2808799122925132, 3, 13, 7, 3, 29, 3170930640063516, 3, 10554975106802636, 5, 3, 53, 939411236308725, 3, 5, 13, 3, 7, 11, 3, 79, 17, 3, 18876511863494688, 5, 3, 17333256221886689, 8788923235963438, 3, 5, 151, 3, 19, 2041889007978710, 3, 67, 11689636518757655, 3, 7, 5, 3, 13, 41, 3, 5, 7, 3, 97, 10106036269343116, 3, 7344739871824441, 11, 3, 419, 5, 3, 19546310083146356, 227]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33618 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33618 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 268945≤d) (hi : d<269457) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33618+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
