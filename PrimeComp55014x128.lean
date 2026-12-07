import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 71, 233, 3, 7, 179, 3, 23129213241601825, 5, 3, 479, 7, 3, 5, 193, 3, 17, 67, 3, 397, 72243179459114560, 3, 11, 5, 3, 7, 49237425321497870, 3, 5, 269, 3, 419, 7, 3, 46288900242577570, 13, 3, 31, 5, 3, 15023177482450341, 43, 3, 5, 11, 3, 7, 401911949014128, 3, 373, 17, 3, 60825514683585550, 5, 3, 11, 46088102125327504, 3, 5, 149, 3, 13, 499, 3, 37, 6474241261761224, 3, 7, 5, 3, 68715720470714234, 197, 3, 5, 7, 3, 137, 11, 3, 27929193694327691, 75018429005714342, 3, 379, 5, 3, 53, 58719410340734483, 3, 5, 383, 3, 67769741550815009, 19, 3, 41, 7, 3, 353, 5, 3, 13, 17, 3, 5, 75178839122838728, 3, 61, 173, 3, 7, 11, 3, 313, 5, 3, 75523029502041954, 7, 3, 5, 15122886712130279, 3, 11, 181, 3, 32724011057279740, 73423128547389779, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55014 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55014 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 440113≤d) (hi : d<441137) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55014+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
