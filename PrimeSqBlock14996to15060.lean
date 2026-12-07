import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14996 : List ℕ := [3, 7, 317, 3, 107, 4412986032704724, 3, 5906643417308792, 5, 3, 11, 10739230478636019, 3, 5, 137, 3, 17, 9522218647315622, 3, 37, 3002421004780640, 3, 7, 5, 3, 149, 4914922469115263, 3, 5, 7, 3, 11232114492583273, 11, 3, 101, 29, 3, 31, 5, 3, 113, 47, 3, 5, 13575877759382990, 3, 19, 233, 3, 13, 7, 3, 4866131539232825, 5, 3, 281, 23, 3, 5, 4043176095888797, 3, 10197627733262085, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14996 : primeBand 14996 values14996=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14996 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 239937≤p) (hi : p<240961) : SquareGoal p := by
  apply primeBand_sound audit14996 pr mod (by omega)
  change p/16<14996+64
  omega
end PowerfulEuclid.Cube.Primitive
