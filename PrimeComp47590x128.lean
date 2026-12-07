import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 50323775676621598, 7, 3, 37322479239603688, 67, 3, 33990288872583583, 5, 3, 197, 11, 3, 5, 373, 3, 7, 23, 3, 127, 14802234966797393, 3, 11, 5, 3, 313, 49631421432911912, 3, 5, 17, 3, 19, 20294544822347472, 3, 149, 27831200950644363, 3, 7, 5, 3, 23, 463, 3, 5, 7, 3, 17, 9818741205315253, 3, 97, 13, 3, 37, 5, 3, 11, 49726288511650936, 3, 5, 293, 3, 37669041689584158, 47, 3, 53509754345907589, 7, 3, 163, 5, 3, 43, 16568786838918446, 3, 5, 367, 3, 13, 11, 3, 7, 17, 3, 38469239306776320, 5, 3, 31197477736839666, 7, 3, 5, 13, 3, 179, 349, 3, 433, 30276801722525085, 3, 17, 5, 3, 7, 22865601571549914, 3, 5, 29, 3, 33287994773993962, 7, 3, 23, 11, 3, 359, 5, 3, 13, 79, 3, 5, 44862422984823235, 3, 7, 31444155001010356, 3, 9059866794053759, 89, 3, 17000008736268484]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 47590 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp47590 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 380721≤d) (hi : d<381745) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<47590+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
