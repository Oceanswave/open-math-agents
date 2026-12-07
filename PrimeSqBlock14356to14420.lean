import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14356 : List ℕ := [13, 3, 19, 5, 3, 12024566397080066, 23, 3, 5, 2269428578805366, 3, 7, 11, 3, 43, 10416409368786563, 3, 41, 5, 3, 5995216858362915, 19, 3, 5, 10677689873676066, 3, 13, 17, 3, 23, 37, 3, 7, 5, 3, 1822353279465240, 4928651023430136, 3, 5, 7, 3, 3633531064009078, 3644288420184578, 3, 17, 11, 3, 4523157015794640, 5, 3, 53, 59, 3, 5, 10034607869379293, 3, 11, 31, 3, 19, 7, 3, 349, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14356 : primeBand 14356 values14356=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14356 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 229697≤p) (hi : p<230721) : SquareGoal p := by
  apply primeBand_sound audit14356 pr mod (by omega)
  change p/16<14356+64
  omega
end PowerfulEuclid.Cube.Primitive
