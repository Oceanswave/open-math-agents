import WiderConicSearch
import LowValue30497
import LowValue30529
import LowValue30577
import LowValue30593
import LowValue30689
import LowValue30817
import LowValue30881
import LowValue30977
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[11,0,3,0,5,3,0,0,3,5,13,3,37,0,3,31,7,3,29,5,3,0,11,3,5,0,3,19,157,3,7,0]
private def accepted : List ℕ:=[30497,30529,30577,30593,30689,30817,30881,30977]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1905+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1905 {b : ℕ} (lo : 30481≤b) (hi : b<30993) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1905,by omega⟩
  have eq : 16*(1905+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30497
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30529
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30577
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30593
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30689
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30817
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30881
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30977
#print axioms conicRange1905
end PrimeQuartic191889.AllSmall
