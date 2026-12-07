import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15444 : List ℕ := [5, 7, 3, 89, 13, 3, 13798564184785197, 173, 3, 9568875133821090, 5, 3, 67, 11, 3, 5, 19, 3, 14863098354524574, 13151368601169834, 3, 349, 7, 3, 11, 5, 3, 17, 14466091584717155, 3, 5, 13694263594473984, 3, 6596105695588216, 2497500235454553, 3, 7, 322024055829370, 3, 6290635412571190, 5, 3, 127, 7, 3, 5, 11, 3, 4872670298205888, 5063724802176612, 3, 29, 37, 3, 19, 5, 3, 7, 440778883000980, 3, 5, 17, 3, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15444 : primeBand 15444 values15444=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15444 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 247105≤p) (hi : p<248129) : SquareGoal p := by
  apply primeBand_sound audit15444 pr mod (by omega)
  change p/16<15444+64
  omega
end PowerfulEuclid.Cube.Primitive
