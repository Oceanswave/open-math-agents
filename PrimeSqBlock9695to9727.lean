import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9695 : List ℕ := [3, 3501070332105023, 3649131643149299, 3, 5, 3287273232167127, 3, 13, 19, 3, 7, 97, 3, 17, 5, 3, 2504592618658868, 7, 3, 5, 11, 3, 2138057761501353, 61, 3, 1831935795005258, 1421748742018947, 3, 3652785300121403, 5, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9695 : primeBand 9695 values9695=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9695 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 155121≤p) (hi : p<155633) : SquareGoal p := by
  apply primeBand_sound audit9695 pr mod (by omega)
  change p/16<9695+32
  omega
end PowerfulEuclid.Cube.Primitive
