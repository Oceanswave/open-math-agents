import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11638759324115760, 7, 3, 7942696859486103, 177857900805814, 3, 19, 5, 3, 1877497633595734, 23, 3, 5, 277, 3, 7, 179, 3, 241, 683236194891730, 3, 13, 5, 3, 17, 19, 3, 5, 4964661570412754, 3, 6921077457761807, 12024566397080066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28691 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28691 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 229529≤d) (hi : d<229785) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28691+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
