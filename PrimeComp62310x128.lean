import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 3, 49337488342681509, 5, 3, 71024678936450278, 47, 3, 5, 11, 3, 79, 97609693435470268, 3, 17, 41, 3, 7, 5, 3, 11, 37, 3, 5, 7, 3, 48956492321554319, 31, 3, 29, 349, 3, 251, 5, 3, 40691213566419333, 19, 3, 5, 239, 3, 73, 11, 3, 9420817055705537, 7, 3, 87744405698597834, 5, 3, 95826995478297934, 53, 3, 5, 83, 3, 41, 105156786453060825, 3, 7, 22754126754515352, 3, 91814378940716470, 5, 3, 17, 7, 3, 5, 36403103092969062, 3, 383, 13, 3, 19, 11, 3, 337, 5, 3, 7, 83178661530818948, 3, 5, 617, 3, 11, 7, 3, 31, 71, 3, 67, 5, 3, 37, 433, 3, 5, 17, 3, 7, 223, 3, 53, 118929293318014328, 3, 281, 5, 3, 37226000234090883, 13, 3, 5, 73, 3, 17, 157, 3, 11, 31, 3, 7, 5, 3, 71785035614557004, 307, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 62310 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp62310 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 498481≤d) (hi : d<499505) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<62310+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
