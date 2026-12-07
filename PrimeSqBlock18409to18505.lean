import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18409 : List ℕ := [5, 3, 271, 13, 3, 5, 2520616353969870, 3, 20214499813674355, 157, 3, 7, 47, 3, 281, 5, 3, 113, 7, 3, 5, 131, 3, 41, 23, 3, 137, 97, 3, 11, 5, 3, 7, 1313394625106220, 3, 5, 421, 3, 18337257849206057, 7, 3, 17128541545124995, 13, 3, 29, 5, 3, 23, 21153038591376977, 3, 5, 11, 3, 7, 17, 3, 4391132876797696, 359, 3, 47, 5, 3, 11, 13224259256508463, 3, 5, 5737720957929151, 3, 13, 59, 3, 17, 19, 3, 7, 5, 3, 25001325179163747, 53, 3, 5, 7, 3, 13164781370001322, 11, 3, 223, 16278374946533327, 3, 43, 5, 3, 15569407631562460, 23, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18409 : primeBand 18409 values18409=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18409 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 294545≤p) (hi : p<296081) : SquareGoal p := by
  apply primeBand_sound audit18409 pr mod (by omega)
  change p/16<18409+96
  omega
end PowerfulEuclid.Cube.Primitive
