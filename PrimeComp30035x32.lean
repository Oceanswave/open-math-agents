import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 7, 3, 5, 167, 3, 17, 149, 3, 4914922469115263, 11, 3, 271, 5, 3, 7, 13, 3, 5, 11232114492583273, 3, 11, 7, 3, 5502813009565625, 101, 3, 29, 5, 3, 19, 31]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30035 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30035 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 240281≤d) (hi : d<240537) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30035+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
