import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5977940637062725, 7, 3, 9798055193511331, 5, 3, 7449635630438447, 4269987030227530, 3, 5, 2406695470695358, 3, 67, 11, 3, 7, 17, 3, 61, 5, 3, 101, 7, 3, 5, 157, 3, 89, 59, 3, 13, 9331511625762869]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28019 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28019 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 224153≤d) (hi : d<224409) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28019+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
