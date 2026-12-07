import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12692 : List ℕ := [3, 43, 5, 3, 11, 223, 3, 5, 17, 3, 7692652685417456, 5171292601105530, 3, 13, 23, 3, 7, 5, 3, 29, 5215621987333011, 3, 5, 7, 3, 17, 11, 3, 271, 37, 3, 270674670642029, 5, 3, 882188441151330, 269, 3, 5, 353, 3, 2975732828136561, 41, 3, 1439125288901066, 7, 3, 3820081889622602, 5, 3, 6487887534231385, 4295261139562498, 3, 5, 6888216159452331, 3, 6033316428635165, 4819606143235931, 3, 7, 11, 3, 107, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12692 : primeBand 12692 values12692=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12692 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 203073≤p) (hi : p<204097) : SquareGoal p := by
  apply primeBand_sound audit12692 pr mod (by omega)
  change p/16<12692+64
  omega
end PowerfulEuclid.Cube.Primitive
