import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18025 : List ℕ := [19, 3, 948110327728698, 7, 3, 19376827211091377, 11, 3, 8305204244959124, 5, 3, 19739672510738400, 131, 3, 5, 31, 3, 7, 11457953150908005, 3, 47, 173, 3, 13, 5, 3, 11416396929715609, 10264776017656782, 3, 5, 17, 3, 12830996017812025, 9350740297570887, 3, 101, 13, 3, 7, 5, 3, 181, 467, 3, 5, 7, 3, 17, 11147117758260865, 3, 11, 29, 3, 9096052037701196, 5, 3, 23272230967467306, 19, 3, 5, 14726957509148015, 3, 13, 23, 3, 241, 7, 3, 18581212795706455, 5, 3, 139, 11, 3, 5, 13, 3, 31, 107, 3, 7, 17, 3, 11, 5, 3, 23, 7, 3, 5, 14699364332574384, 3, 89, 9290340001522264, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18025 : primeBand 18025 values18025=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18025 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 288401≤p) (hi : p<289937) : SquareGoal p := by
  apply primeBand_sound audit18025 pr mod (by omega)
  change p/16<18025+96
  omega
end PowerfulEuclid.Cube.Primitive
