import WiderConicSearch
import LowValue50993
import LowValue51137
import LowValue51169
import LowValue51217
import LowValue51329
import LowValue51361
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,19,0,3,5,43,3,11,47,3,7,0,3,0,5,3,0,7,3,5,19,3,23,0,3,0,83,3,101,5,3,7]
private def accepted : List ℕ:=[50993,51137,51169,51217,51329,51361]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3185+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3185 {b : ℕ} (lo : 50961≤b) (hi : b<51473) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3185,by omega⟩
  have eq : 16*(3185+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50993
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51137
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51169
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51217
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51329
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51361
#print axioms conicRange3185
end PrimeQuartic191889.AllSmall
