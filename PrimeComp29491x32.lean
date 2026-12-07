import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 5, 3, 11, 83, 3, 5, 409, 3, 53, 1491956895929287, 3, 7, 13, 3, 113, 5, 3, 47, 7, 3, 5, 17, 3, 5288404534069165, 11, 3, 5556484352986253, 139, 3, 59]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29491 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29491 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 235929≤d) (hi : d<236185) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29491+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
