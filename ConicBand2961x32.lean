import WiderConicSearch
import LowValue47441
import LowValue47521
import LowValue47569
import LowValue47617
import LowValue47681
import LowValue47713
import LowValue47777
import LowValue47809
import LowValue47857
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[11,83,3,5,0,3,29,13,3,0,7,3,0,5,3,0,19,3,5,0,3,0,11,3,7,0,3,0,5,3,0,7]
private def accepted : List ℕ:=[47441,47521,47569,47617,47681,47713,47777,47809,47857]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2961+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2961 {b : ℕ} (lo : 47377≤b) (hi : b<47889) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2961,by omega⟩
  have eq : 16*(2961+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47441
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47521
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47569
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47617
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47681
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47713
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47777
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47809
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47857
#print axioms conicRange2961
end PrimeQuartic191889.AllSmall
