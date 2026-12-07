import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13588 : List ℕ := [7104507498835979, 3, 7, 9657906436467627, 3, 2350359072710778, 5, 3, 43, 7, 3, 5, 167, 3, 13, 23, 3, 6250535461223411, 7633510371068778, 3, 239, 5, 3, 7, 3066740429957767, 3, 5, 13, 3, 19, 7, 3, 11, 243130433372982, 3, 4264583482372865, 5, 3, 23, 47, 3, 5, 5950174778073474, 3, 7, 331, 3, 17, 19, 3, 31, 5, 3, 13, 11, 3, 5, 233, 3, 67, 139, 3, 6996678454215465, 5585979766305257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13588 : primeBand 13588 values13588=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13588 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 217409≤p) (hi : p<218433) : SquareGoal p := by
  apply primeBand_sound audit13588 pr mod (by omega)
  change p/16<13588+64
  omega
end PowerfulEuclid.Cube.Primitive
