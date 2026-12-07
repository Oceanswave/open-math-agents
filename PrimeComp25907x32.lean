import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3763998765575303, 5, 3, 17, 97, 3, 5, 379, 3, 8330147841640707, 13, 3, 101, 7, 3, 2746413455800771, 5, 3, 2047266349657025, 7427029687600439, 3, 5, 435644846027994, 3, 11, 2080893419867188, 3, 7, 3133898239047135, 3, 4096246395135432, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25907 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25907 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 207257≤d) (hi : d<207513) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25907+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
