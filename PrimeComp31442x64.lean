import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 5, 3, 6919299495663241, 197, 3, 5, 43, 3, 10005914455666656, 17, 3, 29, 13, 3, 7, 5, 3, 109, 23, 3, 5, 7, 3, 139, 6156015097389840, 3, 17, 770839066066833, 3, 73, 5, 3, 11, 7589249712624308, 3, 5, 5557313073855315, 3, 13, 7142258041160447, 3, 23, 7, 3, 8009561197628974, 5, 3, 19, 191, 3, 5, 13, 3, 2909958596095799, 11, 3, 7, 11825558901052921, 3, 12864588656635351, 5, 3, 103]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31442 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31442 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 251537≤d) (hi : d<252049) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31442+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
