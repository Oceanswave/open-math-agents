import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 41919887442451607, 23, 3, 5, 56416516734198236, 3, 71, 54486215774021082, 3, 59, 11, 3, 7, 5, 3, 49284967640961835, 43, 3, 5, 7, 3, 11, 17477056749933295, 3, 13, 68213379876495724, 3, 11169910503991011, 5, 3, 241, 52571036858843296, 3, 5, 2844141451667072, 3, 9393023792076, 13, 3, 17805281321654147, 7, 3, 61732656025525004, 5, 3, 37, 45015418567010246, 3, 5, 60622433738074836, 3, 30554090016619378, 53, 3, 7, 29, 3, 4481012110166150, 5, 3, 613, 7, 3, 5, 181, 3, 113, 47, 3, 19978288980169442, 23, 3, 40136070114172451, 5, 3, 7, 11, 3, 5, 30528960528647393, 3, 19, 7, 3, 29, 60036580698405233, 3, 11, 5, 3, 617, 83, 3, 5, 58600222405636930, 3, 7, 73, 3, 199, 19, 3, 13, 5, 3, 17, 31, 3, 5, 11, 3, 17374276151788185, 127, 3, 47, 13, 3, 7, 5, 3, 11, 32654957188491849, 3, 5, 7, 3, 193]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51814 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51814 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 414513≤d) (hi : d<415537) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51814+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
