import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20233 : List ℕ := [7, 3, 569, 41, 3, 181, 5, 3, 31, 11, 3, 5, 13, 3, 7, 17, 3, 23, 29, 3, 11, 5, 3, 13566582175486196, 475494415213928, 3, 5, 17123430226550810, 3, 73, 27900916085759152, 3, 17, 71, 3, 7, 5, 3, 13, 31, 3, 5, 7, 3, 41, 26507000637881677, 3, 29, 6709680091481540, 3, 8501556831809019, 5, 3, 11, 7289919604122394, 3, 5, 7897745963353185, 3, 30139905068559639, 20013952576615113, 3, 173, 7, 3, 79, 5, 3, 47, 157, 3, 5, 19, 3, 59, 11, 3, 7, 28462658024830154, 3, 23570690596498372, 5, 3, 17, 7, 3, 5, 139, 3, 1796052652120664, 13, 3, 20998564035897921, 26681593619993894, 3, 3843209051544708]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20233 : primeBand 20233 values20233=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20233 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 323729≤p) (hi : p<325265) : SquareGoal p := by
  apply primeBand_sound audit20233 pr mod (by omega)
  change p/16<20233+96
  omega
end PowerfulEuclid.Cube.Primitive
