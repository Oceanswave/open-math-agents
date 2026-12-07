import WiderConicSearch
import LowValue51473
import LowValue51521
import LowValue51697
import LowValue51713
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,3,5,0,3,31,7,3,11,71,3,13,5,3,0,0,3,5,191,3,7,103,3,47,13,3,19,5,3,167,11,3]
private def accepted : List ℕ:=[51473,51521,51697,51713]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3217+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3217 {b : ℕ} (lo : 51473≤b) (hi : b<51985) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3217,by omega⟩
  have eq : 16*(3217+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51473
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51521
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51697
  · exact PowerfulEuclid.Cube.Primitive.Masks.low51713
#print axioms conicRange3217
end PrimeQuartic191889.AllSmall
