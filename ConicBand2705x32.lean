import WiderConicSearch
import LowValue43313
import LowValue43441
import LowValue43457
import LowValue43553
import LowValue43633
import LowValue43649
import LowValue43777
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,29,0,3,5,131,3,7,83,3,0,0,3,157,5,3,13,0,3,5,59,3,0,0,3,11,37,3,7,5,3,0]
private def accepted : List ℕ:=[43313,43441,43457,43553,43633,43649,43777]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2705+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2705 {b : ℕ} (lo : 43281≤b) (hi : b<43793) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2705,by omega⟩
  have eq : 16*(2705+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43313
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43441
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43457
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43553
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43633
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43649
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43777
#print axioms conicRange2705
end PrimeQuartic191889.AllSmall
