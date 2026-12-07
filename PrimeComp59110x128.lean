import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 37, 3, 7, 5859152599991786, 3, 63768138675725319, 5, 3, 29, 7, 3, 5, 74857567714523434, 3, 68655629835970790, 41, 3, 11, 23, 3, 13, 5, 3, 7, 89778486815506953, 3, 5, 73, 3, 43, 7, 3, 31, 13, 3, 61, 5, 3, 103203365606507825, 11, 3, 5, 19, 3, 7, 78868764778583097, 3, 211, 317, 3, 11, 5, 3, 27142825143154808, 127, 3, 5, 6276935362864241, 3, 13, 567309776628594, 3, 277, 31, 3, 7, 5, 3, 43273329280088987, 53, 3, 5, 7, 3, 37, 14510807911362986, 3, 99343242486695991, 359, 3, 19, 5, 3, 11, 17, 3, 5, 23, 3, 137, 74327503795318195, 3, 101027939382185407, 7, 3, 29, 5, 3, 13, 19, 3, 5, 47, 3, 52972309751010665, 11, 3, 7, 14972998980403882, 3, 23, 5, 3, 229, 7, 3, 5, 70172306226966469, 3, 613, 8433301442385503, 3, 53, 631, 3, 31]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 59110 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp59110 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 472881≤d) (hi : d<473905) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<59110+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
