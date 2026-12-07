import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16009 : List ℕ := [5, 3, 19, 7, 3, 5, 17, 3, 29, 11, 3, 13, 14089852130932689, 3, 3367913481946140, 5, 3, 7, 347, 3, 5, 19, 3, 17, 7, 3, 8227332544123694, 15227006814417278, 3, 12732905256733755, 5, 3, 23, 223, 3, 5, 12095110980370557, 3, 7, 433, 3, 14224922684317402, 11, 3, 113, 5, 3, 31, 109, 3, 5, 293, 3, 11, 157, 3, 401, 17, 3, 7, 5, 3, 47, 13, 3, 5, 7, 3, 71, 2821732641559063, 3, 15080660464446412, 13439805236631504, 3, 17, 5, 3, 163, 19, 3, 5, 43, 3, 8961802117639098, 5868768920257668, 3, 11, 7, 3, 13, 5, 3, 73, 53, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16009 : primeBand 16009 values16009=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16009 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 256145≤p) (hi : p<257681) : SquareGoal p := by
  apply primeBand_sound audit16009 pr mod (by omega)
  change p/16<16009+96
  omega
end PowerfulEuclid.Cube.Primitive
