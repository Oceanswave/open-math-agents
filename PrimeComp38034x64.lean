import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [53, 3, 97, 7, 3, 23, 163, 3, 11, 5, 3, 19, 13, 3, 5, 5246038784872758, 3, 7, 13185024585079575, 3, 14079062387584640, 167, 3, 24541576148775029, 5, 3, 994018640546246, 9449792192352322, 3, 5, 11, 3, 29, 14173827447720168, 3, 24751086160217706, 2023710667568586, 3, 7, 5, 3, 11, 18964247068525212, 3, 5, 7, 3, 67, 17, 3, 127, 13, 3, 53, 5, 3, 461, 21231697789404115, 3, 5, 41, 3, 37, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38034 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38034 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 304273≤d) (hi : d<304785) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38034+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
