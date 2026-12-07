import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 109, 23, 3, 18581150955724716, 5, 3, 7, 74192219892410300, 3, 5, 37, 3, 29, 7, 3, 17, 11, 3, 31, 5, 3, 107, 53, 3, 5, 449, 3, 7, 101, 3, 281, 27844761873841325, 3, 74839329098454353, 5, 3, 1599330482053366, 103, 3, 5, 84608087491720596, 3, 19, 41, 3, 13, 116405165317656527, 3, 7, 5, 3, 38816485682006047, 110208523838326704, 3, 5, 7, 3, 461, 13, 3, 11, 19, 3, 97, 5, 3, 17, 47, 3, 5, 23, 3, 641, 83, 3, 53, 7, 3, 599, 5, 3, 88443905351341559, 11, 3, 5, 139, 3, 28606626650467380, 239, 3, 7, 43, 3, 11, 5, 3, 60933803390921939, 7, 3, 5, 17, 3, 88231487509920992, 75070006376777339, 3, 79552003158787510, 70524355499332241, 3, 98810505162982649, 5, 3, 7, 103826344285515635, 3, 5, 11, 3, 17, 7, 3, 88422584850764691, 37, 3, 13, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 61542 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp61542 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 492337≤d) (hi : d<493361) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<61542+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
