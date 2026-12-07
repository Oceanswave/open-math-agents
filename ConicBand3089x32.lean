import WiderConicSearch
import LowValue49537
import LowValue49601
import LowValue49633
import LowValue49681
import LowValue49697
import LowValue49921
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,7,19,3,11,5,3,0,7,3,5,0,3,0,131,3,0,0,3,223,5,3,7,29,3,5,11,3,53,7,3,0]
private def accepted : List ℕ:=[49537,49601,49633,49681,49697,49921]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3089+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3089 {b : ℕ} (lo : 49425≤b) (hi : b<49937) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3089,by omega⟩
  have eq : 16*(3089+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49537
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49601
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49633
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49681
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49697
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49921
#print axioms conicRange3089
end PrimeQuartic191889.AllSmall
