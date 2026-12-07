import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 614695212544421, 3, 5301086739972131, 7, 3, 8176473085831479, 11, 3, 17, 5, 3, 2447962452091991, 13, 3, 5, 71, 3, 7, 139, 3, 1449430583911584, 29, 3, 4630478955037287, 5, 3, 37, 5667344068942956, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25747 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25747 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 205977≤d) (hi : d<206233) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25747+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
