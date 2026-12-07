import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 89, 3, 167, 17, 3, 7, 71, 3, 199, 5, 3, 19, 7, 3, 5, 13871544828953659, 3, 107, 277, 3, 11, 76882334843359594, 3, 307, 5, 3, 7, 31, 3, 5, 19, 3, 37, 7, 3, 10823412722647817, 29792375274270429, 3, 13, 5, 3, 3612030509573507, 11, 3, 5, 29, 3, 7, 173, 3, 20626534962986161, 13, 3, 11, 5, 3, 59, 65144216977127922, 3, 5, 65183631786502951, 3, 23, 487, 3, 89947835682249789, 14430148807074541, 3, 7, 5, 3, 17, 68143572244749217, 3, 5, 7, 3, 13, 47, 3, 83390158634812571, 43, 3, 53, 5, 3, 11, 19, 3, 5, 13, 3, 113, 41, 3, 35650464999029066, 7, 3, 68310019482670597, 5, 3, 337, 331, 3, 5, 17, 3, 163, 11, 3, 7, 547, 3, 75419648563056104, 5, 3, 13, 7, 3, 5, 31, 3, 17, 51954098412734886, 3, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 60262 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp60262 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 482097≤d) (hi : d<483121) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<60262+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
