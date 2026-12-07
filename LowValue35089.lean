import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10114196440018,33088710969951,32304630584228,10898276825741]
private def r35089 : RootData:=⟨35089,10114196440018⟩
private theorem cv35089 : Covers (35089^3) r35089.rs := r35089.cover (by unfold RootData.ok r35089; norm_num)
private theorem cover : Covers (35089^3) roots:=by
  rw [show roots=r35089.rs by decide +kernel]
  exact cv35089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35089 6572891 10114196440018=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35089 6572891 33088710969951=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35089 6572891 32304630584228=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35089 6572891 10898276825741=false := by decide +kernel
theorem low35089 : SquareGoal 35089:=by
  apply via_roots (ps:=mods) (T:=6572891) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
