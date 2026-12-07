import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values31155 : List ℕ := [29, 49337488342681509, 3, 47, 5, 3, 97609693435470268, 17, 3, 5, 11, 3, 7, 48956492321554319, 3, 349, 251, 3, 19, 5, 3, 11, 9420817055705537, 3, 5, 95826995478297934, 3, 83, 41, 3, 22754126754515352, 91814378940716470, 3, 7, 5, 3, 13, 19, 3, 5, 7, 3, 617, 11, 3, 71, 67, 3, 433, 5, 3, 223, 53, 3, 5, 37226000234090883, 3, 73, 17, 3, 31, 7, 3, 307, 5, 3, 23, 59, 3, 5, 84842728212373540, 3, 100966061651606721, 7944690732079578, 3, 7, 11, 3, 121164981336664411, 5, 3, 311, 7, 3, 5, 97, 3, 11, 13, 3, 163, 31, 3, 86945645000390215, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit31155 : primeBand 31155 values31155=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom31155 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 498481≤p) (hi : p<500001) : SquareGoal p := by
  apply primeBand_sound audit31155 pr mod (by omega)
  change p/16<31155+95
  omega
end PowerfulEuclid.Cube.Primitive
