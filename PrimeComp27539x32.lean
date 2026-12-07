import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 53, 3, 13, 5, 3, 6088794956832778, 4766055165520832, 3, 5, 61, 3, 7, 227, 3, 137, 13, 3, 19, 5, 3, 97, 79, 3, 5, 5540814320667418, 3, 161813608887288, 3520479594188548, 3, 4947066386587654, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27539 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27539 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 220313≤d) (hi : d<220569) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27539+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
