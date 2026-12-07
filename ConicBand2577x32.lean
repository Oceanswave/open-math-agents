import WiderConicSearch
import LowValue41233
import LowValue41281
import LowValue41521
import LowValue41537
import LowValue41617
import LowValue41681
import LowValue41729
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,13,3,0,61,3,37,5,3,7,11,3,5,29,3,67,7,3,0,0,3,11,5,3,0,31,3,5,0,3,7,0]
private def accepted : List ℕ:=[41233,41281,41521,41537,41617,41681,41729]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2577+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2577 {b : ℕ} (lo : 41233≤b) (hi : b<41745) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2577,by omega⟩
  have eq : 16*(2577+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41233
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41281
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41521
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41537
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41617
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41681
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41729
#print axioms conicRange2577
end PrimeQuartic191889.AllSmall
