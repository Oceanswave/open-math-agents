import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[25185001863726,18730986229315,3997952804693,39918035288348]
private def r35281 : RootData:=⟨35281,25185001863726⟩
private theorem cv35281 : Covers (35281^3) r35281.rs := r35281.cover (by unfold RootData.ok r35281; norm_num)
private theorem cover : Covers (35281^3) roots:=by
  rw [show roots=r35281.rs by decide +kernel]
  exact cv35281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35281 6626913 25185001863726=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35281 6626913 18730986229315=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35281 6626913 3997952804693=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35281 6626913 39918035288348=false := by decide +kernel
theorem low35281 : SquareGoal 35281:=by
  apply via_roots (ps:=mods) (T:=6626913) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
