import LowValue12577
import LowValue12641
import LowValue12689
import LowValue12721
import LowValue12833
import LowValue13009
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[3,0,7,3,5,0,3,19,0,3,0,47,3,113,5,3,7,0,3,5,11,3,37,7,3,13,19,3,0,5,3,11]
private def accepted : List ℕ:=[12577,12641,12689,12721,12833,13009]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(785+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange785 {b : ℕ} (lo : 12561≤b) (hi : b<13073) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-785,by omega⟩
  have eq : 16*(785+i.val)+1=b:=by dsimp [i];omega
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
  · exact low12577
  · exact low12641
  · exact low12689
  · exact low12721
  · exact low12833
  · exact low13009
end PowerfulEuclid.Cube.Primitive.Masks
