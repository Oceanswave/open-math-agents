import LowValue10001
import LowValue10081
import LowValue10177
import LowValue10193
import LowValue10273
import LowValue10289
import LowValue10321
import LowValue10337
import LowValue10369
import LowValue10433
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[0,3,79,13,3,0,23,3,7,5,3,0,0,3,5,7,3,0,0,3,0,0,3,0,5,3,11,0,3,5,47,3]
private def accepted : List ℕ:=[10001,10081,10177,10193,10273,10289,10321,10337,10369,10433]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(625+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange625 {b : ℕ} (lo : 10001≤b) (hi : b<10513) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-625,by omega⟩
  have eq : 16*(625+i.val)+1=b:=by dsimp [i];omega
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
  · exact low10001
  · exact low10081
  · exact low10177
  · exact low10193
  · exact low10273
  · exact low10289
  · exact low10321
  · exact low10337
  · exact low10369
  · exact low10433
end PowerfulEuclid.Cube.Primitive.Masks
