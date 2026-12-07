import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [31, 6202310997218638, 3, 149, 5, 3, 41, 17, 3, 5, 7470967645355298, 3, 7652269427947497, 1071019369488467, 3, 13, 7, 3, 4453363202032567, 5, 3, 9012681546721826, 867416526390595, 3, 5, 389, 3, 11, 13, 3, 7, 31]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27059 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27059 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 216473≤d) (hi : d<216729) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27059+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
