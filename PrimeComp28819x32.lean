import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 10034607869379293, 97, 3, 5, 11, 3, 31, 103, 3, 13, 19, 3, 7, 5, 3, 11, 349, 3, 5, 7, 3, 2791742021158016, 13, 3, 29, 10019332874696970, 3, 89, 5, 3, 149]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28819 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28819 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 230553≤d) (hi : d<230809) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28819+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
