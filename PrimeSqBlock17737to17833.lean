import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17737 : List ℕ := [13824333363815416, 3, 5, 19, 3, 15548969904785809, 23, 3, 11, 15739111135246380, 3, 7, 5, 3, 191, 439, 3, 5, 7, 3, 29, 10588633524310593, 3, 5753379891495784, 31, 3, 47, 5, 3, 17, 11, 3, 5, 59, 3, 127, 10276358484832406, 3, 13, 7, 3, 11, 5, 3, 71, 107, 3, 5, 10083641127580882, 3, 19474614084372281, 13, 3, 7, 11306302756530371, 3, 9372363320735635, 5, 3, 5233118693973351, 7, 3, 5, 11, 3, 7191250968548416, 443, 3, 11248493855153541, 7669983734619176, 3, 499, 5, 3, 7, 23, 3, 5, 29, 3, 17, 7, 3, 1696359962522113, 389, 3, 31, 5, 3, 223, 13, 3, 5, 2879111940364098, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17737 : primeBand 17737 values17737=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17737 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 283793≤p) (hi : p<285329) : SquareGoal p := by
  apply primeBand_sound audit17737 pr mod (by omega)
  change p/16<17737+96
  omega
end PowerfulEuclid.Cube.Primitive
