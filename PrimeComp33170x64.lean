import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [79, 13, 3, 5, 41, 3, 47, 16372683722289741, 3, 7, 11, 3, 179, 5, 3, 257, 7, 3, 5, 5736673667305314, 3, 11, 131, 3, 29, 3464419819073534, 3, 13, 5, 3, 7, 151, 3, 5, 109, 3, 211, 7, 3, 23, 13, 3, 37, 5, 3, 41, 14037318263125572, 3, 5, 19, 3, 7, 61, 3, 11, 157, 3, 227, 5, 3, 4767651027222527, 83, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33170 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33170 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 265361≤d) (hi : d<265873) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33170+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
