import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13076 : List ℕ := [3, 7745278790466114, 4061794665336050, 3, 31, 11, 3, 353, 5, 3, 7, 3996368856189825, 3, 5, 2321243532212569, 3, 11, 7, 3, 13, 317, 3, 8451184018767108, 5, 3, 97, 41, 3, 5, 307, 3, 7, 13, 3, 47, 31, 3, 3679948265484854, 5, 3, 4604600837759438, 29, 3, 5, 23, 3, 1439434684987967, 19, 3, 11, 103, 3, 7, 5, 3, 2394278516985740, 243041223703371, 3, 5, 7, 3, 2439895575650294, 6141681981353891, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13076 : primeBand 13076 values13076=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13076 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 209217≤p) (hi : p<210241) : SquareGoal p := by
  apply primeBand_sound audit13076 pr mod (by omega)
  change p/16<13076+64
  omega
end PowerfulEuclid.Cube.Primitive
