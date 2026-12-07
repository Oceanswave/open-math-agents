import WiderConicSearch
import LowValue32561
import LowValue32609
import LowValue32689
import LowValue32801
import LowValue32833
import LowValue32993
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,5,0,3,11,0,3,7,17,3,0,5,3,19,7,3,5,0,3,0,107,3,131,67,3,13,5,3,7,0,3,5]
private def accepted : List ℕ:=[32561,32609,32689,32801,32833,32993]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2033+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2033 {b : ℕ} (lo : 32529≤b) (hi : b<33041) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2033,by omega⟩
  have eq : 16*(2033+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32561
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32609
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32689
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32801
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32833
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32993
#print axioms conicRange2033
end PrimeQuartic191889.AllSmall
