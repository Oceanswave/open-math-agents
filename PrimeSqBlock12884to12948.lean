import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12884 : List ℕ := [3, 29, 4630478955037287, 3, 5667344068942956, 5, 3, 239, 5241759388864895, 3, 5, 19, 3, 7, 3334707347653161, 3, 13, 151, 3, 431, 5, 3, 37, 97, 3, 5, 67, 3, 4490560625176508, 13, 3, 4064479311584733, 11, 3, 7, 5, 3, 17, 47, 3, 5, 7, 3, 11, 131, 3, 443, 8595675458992226, 3, 19, 5, 3, 23, 6587669881776978, 3, 5, 2204055931639777, 3, 4320026018050681, 29, 3, 6044985525738531, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12884 : primeBand 12884 values12884=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12884 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 206145≤p) (hi : p<207169) : SquareGoal p := by
  apply primeBand_sound audit12884 pr mod (by omega)
  change p/16<12884+64
  omega
end PowerfulEuclid.Cube.Primitive
