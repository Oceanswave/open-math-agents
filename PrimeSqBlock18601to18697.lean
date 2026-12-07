import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18601 : List ℕ := [5163863351515152, 3, 11, 5, 3, 349, 13, 3, 5, 167, 3, 21270758750822686, 5080794156797817, 3, 18863258171718749, 7, 3, 17462213115803796, 5, 3, 251, 2625648321806809, 3, 5, 11, 3, 29, 15707130984713889, 3, 7, 307, 3, 13, 5, 3, 11, 7, 3, 5, 23, 3, 379, 313, 3, 269, 13, 3, 2359118647769178, 5, 3, 7, 19, 3, 5, 59, 3, 13170043746080969, 7, 3, 31, 127, 3, 23, 5, 3, 101, 17, 3, 5, 43, 3, 7, 109, 3, 6974633486368015, 20282087536766251, 3, 37, 5, 3, 4054506022655400, 271, 3, 5, 13, 3, 5850901187958339, 103, 3, 19, 11, 3, 7, 5, 3, 2029382299070090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18601 : primeBand 18601 values18601=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18601 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 297617≤p) (hi : p<299153) : SquareGoal p := by
  apply primeBand_sound audit18601 pr mod (by omega)
  change p/16<18601+96
  omega
end PowerfulEuclid.Cube.Primitive
