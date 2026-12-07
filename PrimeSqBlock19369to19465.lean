import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19369 : List ℕ := [5, 3, 15781160790066706, 7, 3, 5, 41, 3, 389, 23900332873291197, 3, 16134470641448256, 17, 3, 900884365031473, 5, 3, 7, 13, 3, 5, 199, 3, 15896532668476448, 7, 3, 11, 83, 3, 17, 5, 3, 43, 153818079192329, 3, 5, 15814582083975117, 3, 7, 47, 3, 29, 21294900148980488, 3, 13, 5, 3, 41, 11, 3, 5, 27158640336641987, 3, 23, 127, 3, 24388985975051404, 13, 3, 7, 5, 3, 19, 17, 3, 5, 7, 3, 353, 21026196386250275, 3, 13523874787364138, 53, 3, 113, 5, 3, 17949081214458781, 2036396488499379, 3, 5, 11, 3, 13, 409, 3, 37, 7, 3, 29950346687565833, 5, 3, 11, 29780031765453520, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19369 : primeBand 19369 values19369=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19369 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 309905≤p) (hi : p<311441) : SquareGoal p := by
  apply primeBand_sound audit19369 pr mod (by omega)
  change p/16<19369+96
  omega
end PowerfulEuclid.Cube.Primitive
