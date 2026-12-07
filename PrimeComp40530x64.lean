import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 71, 5, 3, 83, 7, 3, 5, 11, 3, 4952566488724330, 13, 3, 31, 7208403010680313, 3, 17, 5, 3, 7, 401, 3, 5, 41, 3, 26507000637881677, 7, 3, 23143800890599347, 29, 3, 6709680091481540, 5, 3, 43, 8501556831809019, 3, 5, 23, 3, 7, 11, 3, 7289919604122394, 31, 3, 24467783978765506, 5, 3, 7897745963353185, 13, 3, 5, 30139905068559639, 3, 20013952576615113, 1778689743418385, 3, 29, 173, 3, 7, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40530 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40530 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 324241≤d) (hi : d<324753) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40530+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
