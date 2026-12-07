import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [642635809283362, 3, 5, 29, 3, 523, 7, 3, 41, 4264533472558388, 3, 19, 5, 3, 31703542467485687, 17, 3, 5, 11, 3, 7, 31, 3, 11192603541125525, 191, 3, 45178432429107200, 5, 3, 11, 13, 3, 5, 137, 3, 271, 37, 3, 1096638387846127, 59, 3, 7, 5, 3, 61, 47, 3, 5, 7, 3, 7050598660230800, 11, 3, 23445596620728882, 541, 3, 13, 5, 3, 101, 43340371945591609, 3, 5, 23, 3, 21529334762961822, 17, 3, 19, 7, 3, 40019932856721169, 5, 3, 131, 71, 3, 5, 15260079487883293, 3, 10382710669929675, 16089177320444719, 3, 7, 11, 3, 23, 5, 3, 167, 7, 3, 5, 26518493546484554, 3, 11, 173, 3, 59, 311, 3, 28562882744569835, 5, 3, 7, 61, 3, 5, 13, 3, 37, 7, 3, 33122208375396254, 31, 3, 113, 5, 3, 29, 107, 3, 5, 6446308173784282, 3, 7, 251, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44646 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44646 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 357169≤d) (hi : d<358193) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44646+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
