import WiderConicSearch
import LowValue44353
import LowValue44417
import LowValue44449
import LowValue44497
import LowValue44641
import LowValue44657
import LowValue44753
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[5,23,3,0,13,3,7,0,3,0,5,3,0,7,3,5,11,3,19,31,3,0,0,3,23,5,3,7,0,3,5,71]
private def accepted : List ℕ:=[44353,44417,44449,44497,44641,44657,44753]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2769+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2769 {b : ℕ} (lo : 44305≤b) (hi : b<44817) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2769,by omega⟩
  have eq : 16*(2769+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44353
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44417
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44449
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44497
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44641
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44657
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44753
#print axioms conicRange2769
end PrimeQuartic191889.AllSmall
