import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17929 : List ℕ := [5, 3, 13, 11, 3, 5, 67, 3, 7, 37, 3, 41, 23059698689339485, 3, 11, 5, 3, 5030721989190353, 31, 3, 5, 23, 3, 20536135634510549, 17, 3, 15178133538335741, 11462564419927620, 3, 7, 5, 3, 193, 13686128576982651, 3, 5, 7, 3, 103, 19, 3, 13, 15499949153118654, 3, 23, 5, 3, 11, 383, 3, 5, 13364125334582659, 3, 43, 13, 3, 83, 7, 3, 449, 5, 3, 5751965728213352, 14144278760312453, 3, 5, 18852279298810199, 3, 199, 11, 3, 7, 149, 3, 15388607180472104, 5, 3, 19, 7, 3, 5, 53, 3, 37, 15876067094794812, 3, 22995170025515331, 11291848022772587, 3, 29, 5, 3, 7, 13, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17929 : primeBand 17929 values17929=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17929 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 286865≤p) (hi : p<288401) : SquareGoal p := by
  apply primeBand_sound audit17929 pr mod (by omega)
  change p/16<17929+96
  omega
end PowerfulEuclid.Cube.Primitive
