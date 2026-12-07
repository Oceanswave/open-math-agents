import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [8527260395631994, 107, 3, 19, 5, 3, 359, 37, 3, 5, 13, 3, 24451392665959664, 1359204010822462, 3, 9591336017290319, 7, 3, 29456588496756147, 5, 3, 27777360183443068, 19, 3, 5, 23, 3, 17, 29793439766541776, 3, 7, 11, 3, 53, 5, 3, 13, 7, 3, 5, 61, 3, 11, 23807126965659963, 3, 6260344435219511, 1433260584974645, 3, 23, 5, 3, 7, 13375535722959961, 3, 5, 8941897657363186, 3, 29627534072277440, 7, 3, 19, 17, 3, 67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41234 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41234 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 329873≤d) (hi : d<330385) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41234+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
