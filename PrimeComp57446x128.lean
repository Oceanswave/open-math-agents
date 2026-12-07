import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 37, 3, 20849291596358997, 197, 3, 461, 5, 3, 7, 51735470672218942, 3, 5, 139, 3, 103, 7, 3, 43, 269, 3, 29, 5, 3, 31, 211, 3, 5, 23, 3, 7, 26754223136401558, 3, 11, 54104126810358509, 3, 19, 5, 3, 53, 199, 3, 5, 1999499874965408, 3, 15257543810838483, 89689369161678126, 3, 13, 92471560360498916, 3, 7, 5, 3, 61, 11, 3, 5, 7, 3, 223, 13, 3, 89533107451736491, 41457119785824657, 3, 11, 5, 3, 127, 227, 3, 5, 421, 3, 37, 47, 3, 307, 7, 3, 76893897310309123, 5, 3, 17, 113, 3, 5, 11, 3, 69760689604281672, 68777447766814542, 3, 7, 569, 3, 73791460753079869, 5, 3, 11, 7, 3, 5, 30628119613201601, 3, 40700138443338582, 91023580506069129, 3, 29, 283, 3, 137, 5, 3, 7, 61, 3, 5, 17, 3, 23, 7, 3, 41, 50936503332042412, 3, 13, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57446 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57446 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 459569≤d) (hi : d<460593) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57446+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
