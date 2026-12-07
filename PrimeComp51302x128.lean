import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 5, 3, 37, 13, 3, 5, 7, 3, 14441442599335090, 42292801305169238, 3, 6980677901366435, 43, 3, 199, 5, 3, 1925942093123653, 151, 3, 5, 71, 3, 19, 33570743393263377, 3, 283, 7, 3, 13, 5, 3, 463, 181, 3, 5, 61, 3, 11, 17, 3, 7, 13, 3, 67, 5, 3, 11490412188036626, 7, 3, 5, 42387868803538739, 3, 23, 66347829654345537, 3, 17, 641, 3, 193, 5, 3, 7, 50579857796023220, 3, 5, 12768934358912024, 3, 13, 7, 3, 11, 51196936258856195, 3, 29, 5, 3, 39416048965885581, 69037043021353712, 3, 5, 13, 3, 7, 227, 3, 14322656741985380, 53, 3, 137, 5, 3, 71, 11, 3, 5, 34439897978778024, 3, 43, 19, 3, 41814591994668358, 51578069678708548, 3, 7, 5, 3, 13, 59, 3, 5, 7, 3, 37, 33326343229808004, 3, 41, 41266050255878117, 3, 97, 5, 3, 23, 6193690909127602, 3, 5, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51302 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51302 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 410417≤d) (hi : d<411441) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51302+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
