import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [97, 1503853644315092, 3, 13, 5, 3, 11, 269, 3, 5, 4846962256388489, 3, 7, 31, 3, 67, 13, 3, 313, 5, 3, 157, 17, 3, 5, 15281076757307295, 3, 19, 11, 3, 43, 761109068547502, 3, 7, 5, 3, 13382872805198584, 1838022348128764, 3, 5, 7, 3, 13, 7963482036748761, 3, 5309171895681974, 19, 3, 191, 5, 3, 3590462262632778, 29, 3, 5, 13, 3, 23, 8440862508440614, 3, 15053114695018435, 7, 3, 61]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31634 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31634 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 253073≤d) (hi : d<253585) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31634+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
