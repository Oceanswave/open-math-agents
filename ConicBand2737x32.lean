import WiderConicSearch
import LowValue43793
import LowValue43873
import LowValue43889
import LowValue43969
import LowValue44017
import LowValue44081
import LowValue44129
import LowValue44257
import LowValue44273
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,3,5,7,3,0,0,3,167,53,3,0,5,3,0,11,3,5,0,3,31,0,3,13,7,3,11,5,3,0,0,3]
private def accepted : List ℕ:=[43793,43873,43889,43969,44017,44081,44129,44257,44273]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2737+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2737 {b : ℕ} (lo : 43793≤b) (hi : b<44305) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2737,by omega⟩
  have eq : 16*(2737+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43793
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43873
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43889
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43969
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44017
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44081
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44129
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44257
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44273
#print axioms conicRange2737
end PrimeQuartic191889.AllSmall
