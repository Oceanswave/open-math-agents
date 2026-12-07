import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18121 : List ℕ := [16979714768845449, 3, 17, 5, 3, 7, 12195180179883817, 3, 5, 11, 3, 20647371982344073, 7, 3, 16686488789520422, 61, 3, 4566971248170134, 5, 3, 11, 281, 3, 5, 41, 3, 7, 2716744787036653, 3, 149, 83, 3, 127, 5, 3, 16130018956021050, 17, 3, 5, 37, 3, 10479378691844000, 11, 3, 13, 11916766918111022, 3, 7, 5, 3, 16323635079245625, 479, 3, 5, 7, 3, 19, 13, 3, 23, 4055356757292156, 3, 59, 5, 3, 41, 2748932385689138, 3, 5, 8946015201096419, 3, 29, 3212820287187274, 3, 31, 7, 3, 15270790122129054, 5, 3, 16729995847495786, 179, 3, 5, 163, 3, 11, 17, 3, 7, 18035553450761072, 3, 433, 5, 3, 24076955877943123]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18121 : primeBand 18121 values18121=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18121 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 289937≤p) (hi : p<291473) : SquareGoal p := by
  apply primeBand_sound audit18121 pr mod (by omega)
  change p/16<18121+96
  omega
end PowerfulEuclid.Cube.Primitive
