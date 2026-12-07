import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18217 : List ℕ := [7, 3, 5, 23325708662725016, 3, 53, 7433411039035713, 3, 17, 23, 3, 20274444663278666, 5, 3, 7, 487, 3, 5, 139, 3, 109, 7, 3, 11, 7001019536544653, 3, 13, 5, 3, 443, 181, 3, 5, 29, 3, 7, 19, 3, 1643265801972879, 13, 3, 61, 5, 3, 157, 11, 3, 5, 6496099177205572, 3, 331, 41, 3, 67, 37, 3, 7, 5, 3, 17, 229, 3, 5, 7, 3, 13, 43, 3, 14584960216236141, 3114809886207061, 3, 31, 5, 3, 19, 3515058547028801, 3, 5, 11, 3, 15778504046965778, 137, 3, 20558855405358473, 7, 3, 11397432426374025, 5, 3, 11, 499, 3, 5, 17, 3, 21149280075443840]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18217 : primeBand 18217 values18217=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18217 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 291473≤p) (hi : p<293009) : SquareGoal p := by
  apply primeBand_sound audit18217 pr mod (by omega)
  change p/16<18217+96
  omega
end PowerfulEuclid.Cube.Primitive
