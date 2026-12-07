import WiderConicSearch
import LowValue30097
import LowValue30113
import LowValue30161
import LowValue30209
import LowValue30241
import LowValue30449
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[23,3,19,13,3,151,5,3,0,0,3,5,0,3,109,0,3,0,79,3,7,5,3,23,127,3,5,7,3,13,0,3]
private def accepted : List ℕ:=[30097,30113,30161,30209,30241,30449]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1873+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1873 {b : ℕ} (lo : 29969≤b) (hi : b<30481) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1873,by omega⟩
  have eq : 16*(1873+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30097
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30113
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30161
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30209
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30241
  · exact PowerfulEuclid.Cube.Primitive.Masks.low30449
#print axioms conicRange1873
end PrimeQuartic191889.AllSmall
