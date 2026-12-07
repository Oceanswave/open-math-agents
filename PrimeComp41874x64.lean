import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11797901235472201, 3, 19135482226872295, 31, 3, 31386708403313656, 7, 3, 25224690047419991, 5, 3, 13534258357931146, 25794989253596148, 3, 5, 34581551051950016, 3, 139, 11, 3, 7, 25609330834046188, 3, 571, 5, 3, 67, 7, 3, 5, 281, 3, 2444280510875805, 13, 3, 16325987744931311, 30283530036858383, 3, 59, 5, 3, 7, 97, 3, 5, 491, 3, 19, 7, 3, 17, 11, 3, 21776283539652983, 5, 3, 89, 17160724485496776, 3, 5, 1905806058849590, 3, 7, 113]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41874 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41874 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 334993≤d) (hi : d<335505) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41874+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
