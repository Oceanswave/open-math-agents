import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 51148571415030009, 3, 443, 7, 3, 23, 70456182079813302, 3, 59561545502808760, 5, 3, 103863813112526692, 181, 3, 5, 103, 3, 7, 41, 3, 14847431934674324, 17, 3, 107, 5, 3, 479, 62923676535056986, 3, 5, 127, 3, 79647285015594913, 54449756811568729, 3, 409, 11, 3, 7, 5, 3, 67760215512877251, 13, 3, 5, 7, 3, 11, 19, 3, 41101146283688371, 23, 3, 43, 5, 3, 233, 50019625587468470, 3, 5, 31, 3, 80634155909930779, 19029537881924964, 3, 113199109831462732, 7, 3, 13, 5, 3, 53, 17, 3, 5, 121792087331788246, 3, 42440116360654907, 199, 3, 7, 13, 3, 59, 5, 3, 19, 7, 3, 5, 131, 3, 19681390083482919, 113, 3, 101, 43, 3, 63329875048619376, 5, 3, 7, 11, 3, 5, 19, 3, 13, 7, 3, 37, 34318064754197770, 3, 11, 5, 3, 1769849348998718, 78569328573207408, 3, 5, 13, 3, 7, 17, 3, 503]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 62182 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp62182 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 497457≤d) (hi : d<498481) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<62182+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
