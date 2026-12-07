import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16873 : List ℕ := [7, 3, 12238691129948527, 11, 3, 13, 5, 3, 2675835044643993, 17, 3, 5, 19, 3, 7, 15069362350700511, 3, 252069623212202, 13, 3, 31, 5, 3, 15501340976943435, 53, 3, 5, 317, 3, 37, 229, 3, 197, 83, 3, 7, 5, 3, 15962402951951409, 3265376954225864, 3, 5, 7, 3, 13, 15630215265056565, 3, 11, 13562298514983914, 3, 19, 5, 3, 107, 4380232771935849, 3, 5, 13, 3, 19360895211218352, 17, 3, 9584308607280255, 7, 3, 23, 5, 3, 3566303037399655, 11, 3, 5, 29, 3, 263, 13250504711663902, 3, 7, 1456539965719435, 3, 11, 5, 3, 13, 7, 3, 5, 89, 3, 3372902968470647, 5931752534075821, 3, 521, 353, 3, 18064220331670668]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16873 : primeBand 16873 values16873=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16873 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 269969≤p) (hi : p<271505) : SquareGoal p := by
  apply primeBand_sound audit16873 pr mod (by omega)
  change p/16<16873+96
  omega
end PowerfulEuclid.Cube.Primitive
