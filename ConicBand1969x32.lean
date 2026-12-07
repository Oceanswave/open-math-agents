import WiderConicSearch
import LowValue31601
import LowValue31649
import LowValue31729
import LowValue31793
import LowValue31841
import LowValue31873
import LowValue31921
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[5,3,11,139,3,5,0,3,7,0,3,13,29,3,0,5,3,43,0,3,5,0,3,0,11,3,0,109,3,7,5,3]
private def accepted : List ℕ:=[31601,31649,31729,31793,31841,31873,31921]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1969+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1969 {b : ℕ} (lo : 31505≤b) (hi : b<32017) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1969,by omega⟩
  have eq : 16*(1969+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31601
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31649
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31729
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31793
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31841
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31873
  · exact PowerfulEuclid.Cube.Primitive.Masks.low31921
#print axioms conicRange1969
end PrimeQuartic191889.AllSmall
