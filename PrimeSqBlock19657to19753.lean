import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19657 : List ℕ := [721623042750007, 3, 5, 13, 3, 41, 197, 3, 2838244922212182, 7, 3, 137, 5, 3, 29, 163, 3, 5, 23, 3, 37, 19, 3, 7, 11, 3, 31, 5, 3, 13, 7, 3, 5, 47, 3, 11, 487, 3, 181, 151, 3, 23, 5, 3, 7, 43, 3, 5, 31274585705543424, 3, 14041056620722722, 7, 3, 2879220154092757, 8382683053439172, 3, 29835487576126009, 5, 3, 19, 59, 3, 5, 28796796815756554, 3, 7, 8367017764718895, 3, 11, 10739047975608152, 3, 83, 5, 3, 11055281188335895, 491, 3, 5, 19, 3, 47, 13, 3, 131, 11563529709140390, 3, 7, 5, 3, 19813227305799386, 11, 3, 5, 7, 3, 16742589505515783]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19657 : primeBand 19657 values19657=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19657 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 314513≤p) (hi : p<316049) : SquareGoal p := by
  apply primeBand_sound audit19657 pr mod (by omega)
  change p/16<19657+96
  omega
end PowerfulEuclid.Cube.Primitive
