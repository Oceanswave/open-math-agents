import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 13, 3, 269, 23, 3, 11, 76451529282172962, 3, 21645099820227576, 5, 3, 7, 257, 3, 5, 71, 3, 17, 7, 3, 37, 31, 3, 37728582101895942, 5, 3, 13, 11, 3, 5, 74082928517598039, 3, 7, 19, 3, 64591892793745981, 43, 3, 11, 5, 3, 131, 479, 3, 5, 281, 3, 233, 50268033303269782, 3, 607, 17, 3, 7, 5, 3, 75919177833109924, 37, 3, 5, 7, 3, 55381850121466376, 29, 3, 13, 53, 3, 17, 5, 3, 11, 23, 3, 5, 79, 3, 50194974804920462, 13, 3, 50804217461846153, 7, 3, 31, 5, 3, 71, 70481586940696845, 3, 5, 19, 3, 29, 11, 3, 7, 12421990229742335, 3, 191, 5, 3, 36291346889983617, 7, 3, 5, 347, 3, 63465138295065143, 433, 3, 35971715504975823, 661, 3, 41, 5, 3, 7, 13, 3, 5, 51466006720374052, 3, 43, 7, 3, 1485836217058259]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54502 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54502 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 436017≤d) (hi : d<437041) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54502+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
