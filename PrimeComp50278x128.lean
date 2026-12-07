import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 7, 3, 433, 5, 3, 11, 293, 3, 5, 58057231989369556, 3, 44051230283213975, 13, 3, 7, 33648291879282466, 3, 211, 5, 3, 19, 7, 3, 5, 29, 3, 37, 11, 3, 31, 277, 3, 41, 5, 3, 7, 8234542749389931, 3, 5, 19, 3, 23, 7, 3, 26359193001759804, 41615698929228308, 3, 457, 5, 3, 53, 13, 3, 5, 281, 3, 7, 26883563723665191, 3, 17, 11, 3, 67, 5, 3, 61085698176258631, 48412567030263727, 3, 5, 59, 3, 11, 15017107894949979, 3, 103, 97, 3, 7, 5, 3, 15940036655539705, 101, 3, 5, 7, 3, 179, 23, 3, 43, 13, 3, 271, 5, 3, 59139319245107331, 19, 3, 5, 73, 3, 19400173702804922, 19054035458418988, 3, 11, 7, 3, 1791705238633253, 5, 3, 17, 29, 3, 5, 41, 3, 13, 193, 3, 7, 191, 3, 31, 5, 3, 35639074174662542]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50278 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50278 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 402225≤d) (hi : d<403249) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50278+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
