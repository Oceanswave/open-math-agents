import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 5, 3, 97, 19778671419730343, 3, 5, 21537836476713776, 3, 7, 14109870428176598, 3, 11, 13, 3, 139, 5, 3, 40378692499162563, 23, 3, 5, 17, 3, 89, 19, 3, 12462591174627157, 31, 3, 7, 5, 3, 48008086015560066, 11, 3, 5, 7, 3, 13, 46240327530787380, 3, 23, 233, 3, 11, 5, 3, 73, 33842594927209349, 3, 5, 13, 3, 131, 617, 3, 52159636810302083, 7, 3, 53359572855637430, 5, 3, 19, 449, 3, 5, 11, 3, 41, 101, 3, 7, 17, 3, 55149121009681402, 5, 3, 11, 7, 3, 5, 19, 3, 43, 13391390449961993, 3, 373, 23, 3, 17, 5, 3, 7, 397, 3, 5, 277, 3, 4374332164929814, 7, 3, 2982011645959880, 47, 3, 39008658636864592, 5, 3, 58893582192272708, 281, 3, 5, 17104815619978090, 3, 7, 359, 3, 13, 42566496462121248, 3, 19, 5, 3, 6829464156180718, 17, 3, 5, 43]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 49382 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp49382 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 395057≤d) (hi : d<396081) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<49382+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
