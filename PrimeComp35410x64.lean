import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13527956763978682, 7, 3, 73, 311, 3, 23, 5, 3, 13, 13191067192303826, 3, 5, 11, 3, 7, 29, 3, 31, 17, 3, 37, 5, 3, 11, 16373958139321378, 3, 5, 509, 3, 281, 19, 3, 9966206417552190, 233, 3, 7, 5, 3, 15996101789605980, 4908385629523887, 3, 5, 7, 3, 29, 11, 3, 13, 31, 3, 20761651340855015, 5, 3, 2431653074250015, 151, 3, 5, 37, 3, 22786685245965256, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35410 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35410 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 283281≤d) (hi : d<283793) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35410+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
