import WiderConicSearch
import LowValue37649
import LowValue37889
import LowValue38033
import LowValue38081
import LowValue38113
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,3,7,11,3,29,5,3,37,7,3,5,79,3,11,0,3,13,59,3,43,5,3,7,0,3,5,0,3,0,7,3]
private def accepted : List ℕ:=[37649,37889,38033,38081,38113]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2353+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2353 {b : ℕ} (lo : 37649≤b) (hi : b<38161) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2353,by omega⟩
  have eq : 16*(2353+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37649
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37889
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38033
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38081
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38113
#print axioms conicRange2353
end PrimeQuartic191889.AllSmall
