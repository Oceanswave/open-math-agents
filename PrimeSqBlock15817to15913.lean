import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15817 : List ℕ := [97, 3, 5, 11, 3, 4846962256388489, 7, 3, 13, 313, 3, 17, 5, 3, 11, 43, 3, 5, 13382872805198584, 3, 7, 13, 3, 19, 191, 3, 29, 5, 3, 8440862508440614, 15053114695018435, 3, 5, 2165992396215002, 3, 170466259555896, 11, 3, 8098294724895231, 107, 3, 7, 5, 3, 14807450580851896, 17, 3, 5, 7, 3, 127, 307, 3, 31, 10387486723654391, 3, 10815501581663719, 5, 3, 389, 13, 3, 5, 23, 3, 59, 47, 3, 1640867696193600, 7, 3, 286808089043808, 5, 3, 4502103423265797, 89, 3, 5, 263, 3, 11, 7877453071479289, 3, 7, 29, 3, 13, 5, 3, 157, 7, 3, 5, 83, 3, 12691158729917762]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15817 : primeBand 15817 values15817=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15817 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 253073≤p) (hi : p<254609) : SquareGoal p := by
  apply primeBand_sound audit15817 pr mod (by omega)
  change p/16<15817+96
  omega
end PowerfulEuclid.Cube.Primitive
