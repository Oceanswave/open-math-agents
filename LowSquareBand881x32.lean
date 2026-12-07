import LowValue14177
import LowValue14321
import LowValue14369
import LowValue14401
import LowValue14449
import LowValue14561
import LowValue14593
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[3,11,71,3,7,0,3,13,5,3,53,7,3,5,0,3,31,0,3,0,13,3,0,5,3,7,23,3,5,0,3,0]
private def accepted : List ℕ:=[14177,14321,14369,14401,14449,14561,14593]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(881+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange881 {b : ℕ} (lo : 14097≤b) (hi : b<14609) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-881,by omega⟩
  have eq : 16*(881+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low14177
  · exact low14321
  · exact low14369
  · exact low14401
  · exact low14449
  · exact low14561
  · exact low14593
end PowerfulEuclid.Cube.Primitive.Masks
