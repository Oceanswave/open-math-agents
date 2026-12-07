import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18985 : List ℕ := [23, 3, 7, 11, 3, 17, 113, 3, 15621584912112303, 5, 3, 11413450583900257, 13, 3, 5, 109, 3, 3401297918043877, 16316476354068998, 3, 27031370333796915, 41, 3, 7, 5, 3, 37, 12839237991251338, 3, 5, 7, 3, 53, 97, 3, 163, 11, 3, 13, 5, 3, 13185024585079575, 14079062387584640, 3, 5, 994018640546246, 3, 11, 29, 3, 2023710667568586, 7, 3, 18964247068525212, 5, 3, 17, 127, 3, 5, 461, 3, 41, 37, 3, 7, 19, 3, 23544600393144894, 5, 3, 2272590490981456, 7, 3, 5, 12496793770589053, 3, 13, 31, 3, 11, 107, 3, 59, 5, 3, 7, 197, 3, 5, 13, 3, 23, 7, 3, 9641406174251761]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18985 : primeBand 18985 values18985=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18985 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 303761≤p) (hi : p<305297) : SquareGoal p := by
  apply primeBand_sound audit18985 pr mod (by omega)
  change p/16<18985+96
  omega
end PowerfulEuclid.Cube.Primitive
