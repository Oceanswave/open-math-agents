import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16393 : List ℕ := [73, 3, 11710712671714383, 15501358468705955, 3, 2077291907703584, 5, 3, 397, 7399415452339917, 3, 5, 199, 3, 2978771498404532, 83, 3, 13, 7, 3, 59, 5, 3, 10024651282740134, 193, 3, 5, 53, 3, 103, 13, 3, 7, 89, 3, 31, 5, 3, 17159350936652496, 7, 3, 5, 439, 3, 181, 15095320902320498, 3, 17, 233, 3, 14897790335834922, 5, 3, 7, 11, 3, 5, 17482449585841134, 3, 29, 7, 3, 23, 281, 3, 11, 5, 3, 67, 13, 3, 5, 131, 3, 7, 17301692575272015, 3, 15757970491022280, 13863916563413520, 3, 53, 5, 3, 239, 43, 3, 5, 11, 3, 307, 3199580173332136, 3, 5777655202053530, 19, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16393 : primeBand 16393 values16393=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16393 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 262289≤p) (hi : p<263825) : SquareGoal p := by
  apply primeBand_sound audit16393 pr mod (by omega)
  change p/16<16393+96
  omega
end PowerfulEuclid.Cube.Primitive
