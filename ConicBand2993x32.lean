import WiderConicSearch
import LowValue47969
import LowValue48017
import LowValue48049
import LowValue48161
import LowValue48193
import LowValue48337
import LowValue48353
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,5,173,3,79,0,3,23,0,3,0,5,3,7,13,3,5,0,3,0,7,3,19,11,3,43,5,3,0,0,3,5]
private def accepted : List ℕ:=[47969,48017,48049,48161,48193,48337,48353]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2993+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2993 {b : ℕ} (lo : 47889≤b) (hi : b<48401) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2993,by omega⟩
  have eq : 16*(2993+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47969
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48017
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48049
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48161
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48193
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48337
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48353
#print axioms conicRange2993
end PrimeQuartic191889.AllSmall
