import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 8112224550395195, 3, 19, 5, 3, 13, 7, 3, 5, 11, 3, 59, 41, 3, 37, 8597610752785009, 3, 229, 5, 3, 7, 19, 3, 5, 17, 3, 10306718626714488, 7, 3, 5202697983469004, 10952147158310268]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28979 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28979 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 231833≤d) (hi : d<232089) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28979+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
