import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15721 : List ℕ := [11, 3, 197, 5, 3, 17, 29, 3, 5, 109, 3, 7, 139, 3, 770839066066833, 73, 3, 7589249712624308, 5, 3, 7142258041160447, 23, 3, 5, 19, 3, 13, 2909958596095799, 3, 11825558901052921, 12864588656635351, 3, 7, 5, 3, 29, 61, 3, 5, 7, 3, 6185776632453309, 13084041449349999, 3, 11, 149, 3, 3501500039903699, 5, 3, 167, 409, 3, 5, 832792687221171, 3, 17, 12231452848857485, 3, 15985327820484272, 7, 3, 19, 5, 3, 13, 11, 3, 5, 10559522193569701, 3, 37, 71, 3, 7, 7100026159519128, 3, 11, 5, 3, 12535061347093685, 7, 3, 5, 11276308785448461, 3, 8586833967318163, 31, 3, 131, 17, 3, 503, 5, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15721 : primeBand 15721 values15721=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15721 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 251537≤p) (hi : p<253073) : SquareGoal p := by
  apply primeBand_sound audit15721 pr mod (by omega)
  change p/16<15721+96
  omega
end PowerfulEuclid.Cube.Primitive
