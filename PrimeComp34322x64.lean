import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [37, 5, 3, 17, 17388610370589670, 3, 5, 67, 3, 269, 457, 3, 7, 11, 3, 7804276134506103, 5, 3, 19, 7, 3, 5, 31, 3, 11, 13234148896701498, 3, 283, 97, 3, 3102050143035650, 5, 3, 7, 191, 3, 5, 17, 3, 20049076305568042, 7, 3, 421, 89, 3, 13, 5, 3, 1858296731643737, 131, 3, 5, 11925896281569002, 3, 7, 53, 3, 11, 13, 3, 23, 5, 3, 139]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34322 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34322 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 274577≤d) (hi : d<275089) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34322+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
