import MaskBasis12433x0
import MaskBasis12433x1
import MaskBasis12433x2
import MaskBasis12433x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1252311763975,669575022762,1713801840173,208084946564]
private def r12433 : RootData:=⟨12433,1252311763975⟩
private theorem cov12433 : Covers (12433^3) r12433.rs := r12433.cover (by unfold RootData.ok r12433; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12433^3) rs := by
  rw [show rs=r12433.rs by decide +kernel]
  exact cov12433
theorem value12433 : SquareGoal 12433 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1386321) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12433x0
  · exact clear12433x1
  · exact clear12433x2
  · exact clear12433x3
#print axioms value12433
end PowerfulEuclid.Cube.Primitive.Masks
