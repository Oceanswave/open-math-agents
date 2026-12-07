import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16585 : List ℕ := [79, 3, 41, 47, 3, 11, 179, 3, 7, 5, 3, 131, 29, 3, 5, 7, 3, 109, 211, 3, 13, 37, 3, 14037318263125572, 5, 3, 61, 11, 3, 5, 4767651027222527, 3, 13095028161056487, 13, 3, 798452360303853, 7, 3, 11, 5, 3, 29, 17, 3, 5, 5109418836888464, 3, 53, 15218691061309665, 3, 7, 5584823262875156, 3, 19, 5, 3, 449, 7, 3, 5, 11, 3, 14017499509240582, 8268973887898951, 3, 14244665991157684, 10972974730372473, 3, 9215594068710882, 5, 3, 7, 13, 3, 5, 149, 3, 23, 7, 3, 8231020890550041, 467, 3, 1319152582101271, 5, 3, 359, 61, 3, 5, 14805316587600173, 3, 7, 11, 3, 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16585 : primeBand 16585 values16585=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16585 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 265361≤p) (hi : p<266897) : SquareGoal p := by
  apply primeBand_sound audit16585 pr mod (by omega)
  change p/16<16585+96
  omega
end PowerfulEuclid.Cube.Primitive
