import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 577, 3, 21655917752649472, 7, 3, 17, 5, 3, 11, 20768490756763511, 3, 5, 18394450079499430, 3, 79, 263, 3, 7, 19, 3, 233, 5, 3, 6424160244218115, 7, 3, 5, 67, 3, 13, 11, 3, 27527503202722160, 24849274515445313, 3, 34398560890969122, 5, 3, 7, 17, 3, 5, 13, 3, 19635033882785795, 7, 3, 359, 7684684165380879, 3, 34109532761673498, 5, 3, 41206721418980568, 14704441991988679, 3, 5, 31204173004119952, 3, 7, 33946747435425155, 3, 61]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43346 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43346 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 346769≤d) (hi : d<347281) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43346+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
