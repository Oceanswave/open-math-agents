import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7472307245384699, 3, 53, 13, 3, 11, 479, 3, 7, 5, 3, 67, 347, 3, 5, 7, 3, 37, 23, 3, 19, 41, 3, 23059698689339485, 5, 3, 107, 11, 3, 5, 17, 3, 29, 5030721989190353, 3, 31, 7, 3, 11, 5, 3, 23, 13, 3, 5, 20536135634510549, 3, 17, 21369985772052174, 3, 7, 15178133538335741, 3, 11462564419927620, 5, 3, 16128617316527758, 7, 3, 5, 11, 3, 41]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35858 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35858 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 286865≤d) (hi : d<287377) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35858+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
