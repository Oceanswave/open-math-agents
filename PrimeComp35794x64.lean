import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 199, 21573171572748623, 3, 5, 9249427528593895, 3, 31, 37, 3, 7, 97, 3, 4346602775319990, 5, 3, 13, 7, 3, 5, 23079327742061445, 3, 349, 101, 3, 12564136358802472, 11, 3, 19, 5, 3, 7, 22587354627970775, 3, 5, 6986764767501197, 3, 11, 7, 3, 2636266323494833, 43, 3, 9798169637570673, 5, 3, 7908165483830435, 19, 3, 5, 19349379979103432, 3, 7, 16506640373306920, 3, 13, 22308682115778720, 3, 73, 5, 3, 17, 79, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35794 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35794 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 286353≤d) (hi : d<286865) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35794+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
