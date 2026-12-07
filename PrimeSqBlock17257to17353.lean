import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17257 : List ℕ := [12084089297744840, 3, 5, 23, 3, 139, 9237515628842308, 3, 7, 6284579129601072, 3, 13, 5, 3, 6415955611005472, 7, 3, 5, 2607170641361297, 3, 491, 12198782630438079, 3, 151, 13, 3, 11, 5, 3, 7, 7605542591950072, 3, 5, 17, 3, 13155092610480151, 7, 3, 18515116549522780, 31, 3, 59, 5, 3, 5491037260115179, 15078850077091975, 3, 5, 11, 3, 7, 1319377977725177, 3, 18106729683812225, 14795736558678208, 3, 439, 5, 3, 11, 13647131717442264, 3, 5, 13, 3, 19, 14997713127721135, 3, 41, 8577663380422155, 3, 7, 5, 3, 11718031133999778, 67, 3, 5, 7, 3, 43, 11, 3, 47, 17, 3, 61, 5, 3, 13, 433, 3, 5, 12601641480779481, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17257 : primeBand 17257 values17257=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17257 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 276113≤p) (hi : p<277649) : SquareGoal p := by
  apply primeBand_sound audit17257 pr mod (by omega)
  change p/16<17257+96
  omega
end PowerfulEuclid.Cube.Primitive
