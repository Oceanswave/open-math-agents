import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 31, 19, 3, 421, 5, 3, 61, 13, 3, 5, 23, 3, 14652906189275556, 29, 3, 22254326818188583, 33438851361501664, 3, 7, 5, 3, 19389559477344988, 15283149822993208, 3, 5, 7, 3, 32013620198527153, 67, 3, 11, 31, 3, 13, 5, 3, 17, 12772434157686889, 3, 5, 64912793438823, 3, 29, 20955749771160500, 3, 43, 7, 3, 32007322040233018, 5, 3, 283, 11, 3, 5, 6796851658384748, 3, 191, 19, 3, 7, 277, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41938 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41938 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 335505≤d) (hi : d<336017) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41938+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
