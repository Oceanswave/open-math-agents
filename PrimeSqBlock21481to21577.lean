import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21481 : List ℕ := [31, 3, 19, 5, 3, 7, 59, 3, 5, 37, 3, 23, 7, 3, 239, 11, 3, 29, 5, 3, 4141119928346607, 19, 3, 5, 181, 3, 7, 43, 3, 25860472713540041, 39155840465001385, 3, 21761085480537145, 5, 3, 9449319227725332, 3405413635700836, 3, 5, 23877011875060241, 3, 16801890514594154, 17, 3, 479, 14845303532583818, 3, 7, 5, 3, 1305018834225333, 13, 3, 5, 7, 3, 509, 23, 3, 11, 523, 3, 31, 5, 3, 59, 3054392637833338, 3, 5, 14912097107851176, 3, 61, 67, 3, 353, 7, 3, 13, 5, 3, 23, 11, 3, 5, 17662457288681802, 3, 233, 16565923204119760, 3, 7, 13, 3, 11, 5, 3, 73]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21481 : primeBand 21481 values21481=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21481 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 343697≤p) (hi : p<345233) : SquareGoal p := by
  apply primeBand_sound audit21481 pr mod (by omega)
  change p/16<21481+96
  omega
end PowerfulEuclid.Cube.Primitive
