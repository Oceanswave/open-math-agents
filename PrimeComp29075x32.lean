import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [163, 13, 3, 5, 6793350602483497, 3, 83, 197, 3, 7, 4051572291437323, 3, 47, 5, 3, 409, 7, 3, 5, 746048111774319, 3, 19, 3402824080492499, 3, 11, 2536993475755072, 3, 13, 5, 3, 7, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29075 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29075 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 232601≤d) (hi : d<232857) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29075+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
