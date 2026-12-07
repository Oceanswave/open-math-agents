import LowValue11057
import LowValue11329
import LowValue11393
import LowValue11441
import LowValue11489
import LowValue11521
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[3,61,0,3,13,5,3,7,19,3,5,23,3,47,7,3,29,11,3,0,5,3,31,0,3,5,0,3,7,0,3,0]
private def accepted : List ℕ:=[11057,11329,11393,11441,11489,11521]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(689+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange689 {b : ℕ} (lo : 11025≤b) (hi : b<11537) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-689,by omega⟩
  have eq : 16*(689+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact low11057
  · exact low11329
  · exact low11393
  · exact low11441
  · exact low11489
  · exact low11521
end PowerfulEuclid.Cube.Primitive.Masks
