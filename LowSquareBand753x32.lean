import LowValue12049
import LowValue12097
import LowValue12113
import LowValue12161
import LowValue12193
import LowValue12241
import LowValue12289
import LowValue12401
import LowValue12433
import LowValue12497
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[0,5,3,0,0,3,5,0,3,0,29,3,0,7,3,0,5,3,13,11,3,5,0,3,0,59,3,7,0,3,11,5]
private def accepted : List ℕ:=[12049,12097,12113,12161,12193,12241,12289,12401,12433,12497]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(753+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange753 {b : ℕ} (lo : 12049≤b) (hi : b<12561) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-753,by omega⟩
  have eq : 16*(753+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low12049
  · exact low12097
  · exact low12113
  · exact low12161
  · exact low12193
  · exact low12241
  · exact low12289
  · exact low12401
  · exact low12433
  · exact low12497
end PowerfulEuclid.Cube.Primitive.Masks
