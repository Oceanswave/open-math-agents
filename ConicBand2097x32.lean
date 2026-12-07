import WiderConicSearch
import LowValue33569
import LowValue33601
import LowValue33617
import LowValue33713
import LowValue33809
import LowValue33857
import LowValue33889
import LowValue33937
import LowValue34033
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[13,0,3,0,0,3,7,5,3,31,0,3,5,7,3,47,0,3,43,0,3,0,5,3,0,19,3,5,11,3,0,79]
private def accepted : List ℕ:=[33569,33601,33617,33713,33809,33857,33889,33937,34033]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2097+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2097 {b : ℕ} (lo : 33553≤b) (hi : b<34065) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2097,by omega⟩
  have eq : 16*(2097+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33569
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33601
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33617
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33713
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33809
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33857
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33889
  · exact PowerfulEuclid.Cube.Primitive.Masks.low33937
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34033
#print axioms conicRange2097
end PrimeQuartic191889.AllSmall
