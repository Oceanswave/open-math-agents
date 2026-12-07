import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 6082100150736597, 5, 3, 7, 23, 3, 5, 71, 3, 2821732641559063, 7, 3, 6307453549312373, 15080660464446412, 3, 13439805236631504, 5, 3, 470087665310800, 17, 3, 5, 315021634383003, 3, 7, 163, 3, 19, 6757603378779640, 3, 59, 5, 3, 43, 101, 3, 5, 8961802117639098, 3, 5868768920257668, 850646175627401, 3, 47, 11, 3, 7, 5, 3, 16304044232262063, 13, 3, 5, 7, 3, 11, 73, 3, 53, 31, 3, 16052693283632506, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32146 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32146 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 257169≤d) (hi : d<257681) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32146+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
