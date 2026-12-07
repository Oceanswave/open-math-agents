import WiderConicSearch
import LowValue41761
import LowValue41777
import LowValue41809
import LowValue41953
import LowValue41969
import LowValue42001
import LowValue42017
import LowValue42193
import LowValue42209
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,0,0,3,0,5,3,19,13,3,5,11,3,0,0,3,0,0,3,7,5,3,11,23,3,5,7,3,0,0,3,53]
private def accepted : List ℕ:=[41761,41777,41809,41953,41969,42001,42017,42193,42209]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2609+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2609 {b : ℕ} (lo : 41745≤b) (hi : b<42257) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2609,by omega⟩
  have eq : 16*(2609+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41761
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41777
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41809
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41953
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41969
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42001
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42017
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42193
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42209
#print axioms conicRange2609
end PrimeQuartic191889.AllSmall
