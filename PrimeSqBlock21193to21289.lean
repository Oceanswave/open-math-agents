import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21193 : List ℕ := [23, 3, 14119324166813031, 24468298630335060, 3, 19, 5, 3, 127, 31, 3, 5, 491, 3, 13, 29, 3, 11, 73, 3, 7, 5, 3, 23, 17, 3, 5, 7, 3, 83, 241, 3, 19724772400742387, 14171331915862066, 3, 25701081461901733, 5, 3, 37, 11, 3, 5, 29096681631311244, 3, 29, 419, 3, 25724426875072480, 7, 3, 11, 5, 3, 13, 61, 3, 5, 43, 3, 337, 34823498883635, 3, 7, 239, 3, 14858262624082997, 5, 3, 41, 7, 3, 5, 11, 3, 227, 17, 3, 23657834330230119, 30464803992640326, 3, 13780064815324934, 5, 3, 7, 277, 3, 5, 11762372154445916, 3, 167, 7, 3, 13, 12557846850728586, 3, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21193 : primeBand 21193 values21193=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21193 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 339089≤p) (hi : p<340625) : SquareGoal p := by
  apply primeBand_sound audit21193 pr mod (by omega)
  change p/16<21193+96
  omega
end PowerfulEuclid.Cube.Primitive
