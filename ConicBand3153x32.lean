import WiderConicSearch
import LowValue50497
import LowValue50513
import LowValue50593
import LowValue50641
import LowValue50737
import LowValue50753
import LowValue50833
import LowValue50849
import LowValue50929
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[7,5,3,0,0,3,5,7,3,0,13,3,0,179,3,173,5,3,0,0,3,5,37,3,0,0,3,0,7,3,0,5]
private def accepted : List ℕ:=[50497,50513,50593,50641,50737,50753,50833,50849,50881,50929]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3153+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3153 {b : ℕ} (lo : 50449≤b) (hi : b<50961) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3153,by omega⟩
  have eq : 16*(3153+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50497
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50513
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50593
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50641
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50737
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50753
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50833
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50849
  · have sz:(50881:ℕ).primeFactors.card=3:=by decide +kernel
    omega
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50929
#print axioms conicRange3153
end PrimeQuartic191889.AllSmall
