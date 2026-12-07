import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14932 : List ℕ := [173, 3, 5, 197, 3, 23, 59, 3, 11, 7, 3, 47, 5, 3, 9773029948191223, 19, 3, 5, 318994142892747, 3, 7811698384195118, 419, 3, 7, 7228964362864278, 3, 12189446213758247, 5, 3, 17, 7, 3, 5, 6461284869579963, 3, 13, 6812939472188872, 3, 2330651172024700, 31, 3, 11, 5, 3, 7, 2193756891030466, 3, 5, 13, 3, 12645673573878954, 7, 3, 19, 347, 3, 41, 5, 3, 549296520343615, 4238959012645093, 3, 5, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14932 : primeBand 14932 values14932=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14932 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 238913≤p) (hi : p<239937) : SquareGoal p := by
  apply primeBand_sound audit14932 pr mod (by omega)
  change p/16<14932+64
  omega
end PowerfulEuclid.Cube.Primitive
