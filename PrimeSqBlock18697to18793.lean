import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18697 : List ℕ := [293, 3, 5, 7, 3, 11, 47, 3, 2419089907266216, 191, 3, 19085665157387515, 5, 3, 13, 861125911557232, 3, 5, 37, 3, 6677460061199571, 17, 3, 14006097663721002, 7, 3, 1666070886289314, 5, 3, 3534204674704554, 97, 3, 5, 13562697220246464, 3, 23, 193, 3, 7, 10265061900931438, 3, 173, 5, 3, 26221110609704103, 7, 3, 5, 107, 3, 19, 26769175293805973, 3, 13, 13319035342156901, 3, 31, 5, 3, 7, 11, 3, 5, 41, 3, 26787524451575749, 7, 3, 113, 19, 3, 11, 5, 3, 233, 29, 3, 5, 71, 3, 7, 23, 3, 337237155544516, 24024900942523163, 3, 397, 5, 3, 17, 12053283781328411, 3, 5, 11, 3, 12356509867072552]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18697 : primeBand 18697 values18697=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18697 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 299153≤p) (hi : p<300689) : SquareGoal p := by
  apply primeBand_sound audit18697 pr mod (by omega)
  change p/16<18697+96
  omega
end PowerfulEuclid.Cube.Primitive
