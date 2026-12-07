import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4442858245682075, 5, 3, 4963380738302027, 2461935720190923, 3, 5, 103, 3, 7, 101, 3, 11, 10328391178542019, 3, 457, 5, 3, 13, 53, 3, 5, 17, 3, 37, 29, 3, 313, 13023131325720322, 3, 7, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29747 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29747 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 237977≤d) (hi : d<238233) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29747+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
