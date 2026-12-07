import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 41, 11, 3, 13, 5, 3, 83, 23, 3, 5, 8463047125065019, 3, 11, 31, 3, 17, 7, 3, 5772988766477575, 5, 3, 211, 331, 3, 5, 2434578409159326, 3, 101, 223, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25587 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25587 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 204697≤d) (hi : d<204953) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25587+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
