import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6098655618844799, 5869532051664693, 3, 5, 29, 3, 5105398593871025, 10914933719452484, 3, 329095544426972, 7, 3, 13, 5, 3, 139, 11, 3, 5, 173, 3, 2859788267941893, 17, 3, 7, 13, 3, 11, 5, 3, 6968875816349517, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28115 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28115 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 224921≤d) (hi : d<225177) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28115+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
