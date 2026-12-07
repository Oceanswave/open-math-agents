import WiderConicSearch
import LowValue33073
import LowValue33169
import LowValue33329
import LowValue33361
import LowValue33377
import LowValue33409
import LowValue33457
import LowValue33521
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[19,3,0,7,3,11,13,3,0,5,3,59,167,3,5,23,3,7,0,3,0,0,3,0,5,3,0,11,3,5,0,3]
private def accepted : List ℕ:=[33073,33169,33329,33361,33377,33409,33457,33521]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2065+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2065 {b : ℕ} (lo : 33041≤b) (hi : b<33553) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2065,by omega⟩
  have eq : 16*(2065+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33073
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33169
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33329
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33361
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33377
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33409
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33457
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33521
#print axioms conicRange2065
end PrimeQuartic191889.AllSmall
