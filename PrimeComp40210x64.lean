import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 29, 3, 7, 28415350831311517, 3, 13, 5, 3, 11, 7, 3, 5, 17, 3, 41, 5400171650157742, 3, 26168341854678055, 13, 3, 73, 5, 3, 7, 17362558590991508, 3, 5, 89, 3, 17, 7, 3, 173, 7949853980857446, 3, 23, 5, 3, 10116701034213893, 21832257835116041, 3, 5, 251, 3, 7, 6001638481035040, 3, 11398188290137867, 53, 3, 25819030567054258, 5, 3, 31, 131, 3, 5, 13, 3, 15029258476292818, 107, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40210 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40210 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 321681≤d) (hi : d<322193) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40210+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
