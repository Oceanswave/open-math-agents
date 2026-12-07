import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 47, 283, 3, 7, 5, 3, 20408221908967630, 503, 3, 5, 7, 3, 577, 106174776131907029, 3, 17, 46228870374295438, 3, 29, 5, 3, 35949726166791502, 23, 3, 5, 11, 3, 82506026700549809, 84437644324482266, 3, 227, 7, 3, 71, 5, 3, 11, 13, 3, 5, 62078578480217459, 3, 31, 84706689359210088, 3, 7, 79855494122663455, 3, 79, 5, 3, 37, 7, 3, 5, 59, 3, 61413514217239630, 11, 3, 32742345667880318, 191, 3, 13, 5, 3, 7, 67, 3, 5, 173, 3, 19, 7, 3, 41, 13, 3, 83334939338909867, 5, 3, 68559783478354850, 131, 3, 5, 53, 3, 7, 37, 3, 13335398237572167, 11, 3, 61, 5, 3, 88755468857700339, 347, 3, 5, 17, 3, 11, 211, 3, 29, 46326511547164353, 3, 7, 5, 3, 523, 25208773625267840, 3, 5, 7, 3, 17, 7828150438011598, 3, 379, 14335034844862310, 3, 26063539361604547, 5, 3, 118183288916241540]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 61798 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp61798 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 494385≤d) (hi : d<495409) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<61798+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
