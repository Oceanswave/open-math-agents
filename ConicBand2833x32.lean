import WiderConicSearch
import LowValue45329
import LowValue45361
import LowValue45377
import LowValue45553
import LowValue45569
import LowValue45697
import LowValue45713
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,3,0,0,3,7,5,3,131,37,3,5,7,3,0,0,3,31,11,3,191,5,3,0,0,3,5,67,3,11,19,3]
private def accepted : List ℕ:=[45329,45361,45377,45553,45569,45697,45713]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2833+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2833 {b : ℕ} (lo : 45329≤b) (hi : b<45841) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2833,by omega⟩
  have eq : 16*(2833+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45329
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45361
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45377
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45553
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45569
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45697
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45713
#print axioms conicRange2833
end PrimeQuartic191889.AllSmall
