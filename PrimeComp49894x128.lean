import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 43, 3, 5, 37, 3, 19, 7, 3, 71, 12366558129881759, 3, 23, 5, 3, 56037234226208558, 11, 3, 5, 17, 3, 7, 241, 3, 42711869141375622, 19, 3, 11, 5, 3, 32884819223210388, 51892833704371369, 3, 5, 3597815074572797, 3, 17, 173, 3, 4131104356938055, 38364577850091735, 3, 7, 5, 3, 67, 13, 3, 5, 7, 3, 463, 17732951637135198, 3, 409, 12401478562807719, 3, 4522006717904680, 5, 3, 11, 29, 3, 5, 53, 3, 50808609731725669, 151, 3, 197, 7, 3, 13, 5, 3, 7356160691692336, 3649242622730793, 3, 5, 3383144410878556, 3, 23, 11, 3, 7, 13, 3, 17, 5, 3, 29, 7, 3, 5, 33636076103079371, 3, 439, 8489436944134759, 3, 16389249271218227, 59, 3, 61, 5, 3, 7, 62746357937973960, 3, 5, 3066661748043624, 3, 13, 7, 3, 107, 11, 3, 53, 5, 3, 19, 17, 3, 5, 13, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 49894 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp49894 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 399153≤d) (hi : d<400177) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<49894+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
