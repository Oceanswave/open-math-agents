import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [163, 3, 812126632236452, 7, 3, 3464238966534626, 2214562646942635, 3, 41, 5, 3, 17, 19, 3, 5, 11, 3, 7, 67, 3, 3407748475829043, 73, 3, 913679319549714, 5, 3, 11, 5054594625708888, 3, 5, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23859 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23859 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 190873≤d) (hi : d<191129) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23859+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
