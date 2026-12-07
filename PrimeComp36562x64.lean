import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 13, 3, 43, 7, 3, 17, 14584960216236141, 3, 3114809886207061, 5, 3, 13838149226657398, 31, 3, 5, 11, 3, 7, 19, 3, 3515058547028801, 541, 3, 29, 5, 3, 11, 199, 3, 5, 15778504046965778, 3, 137, 9543349361893971, 3, 13280492300347386, 20558855405358473, 3, 7, 5, 3, 3782499559759453, 11397432426374025, 3, 5, 7, 3, 173, 11, 3, 499, 8665694739190812, 3, 457, 5, 3, 17, 14847456542635339, 3, 5, 21149280075443840, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36562 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36562 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 292497≤d) (hi : d<293009) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36562+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
