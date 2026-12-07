import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 317, 3, 13, 7, 3, 131, 5, 3, 17, 10495019400826367, 3, 5, 167, 3, 31, 13, 3, 7, 109, 3, 8587554097142581, 5, 3, 14635123463665543, 7, 3, 5, 41, 3, 563333383299312, 331, 3, 11, 23, 3, 43, 5, 3, 7, 14657053221594735, 3, 5, 17, 3, 1780659936294392, 7, 3, 263, 71, 3, 277, 5, 3, 29, 11, 3, 5, 6794638651583844, 3, 7, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32530 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32530 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 260241≤d) (hi : d<260753) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32530+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
