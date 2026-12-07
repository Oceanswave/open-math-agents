import WiderConicSearch
import LowValue45841
import LowValue45953
import LowValue46049
import LowValue46273
import LowValue46289
import LowValue46337
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,7,3,109,5,3,71,0,3,5,157,3,13,0,3,7,31,3,163,5,3,61,7,3,5,13,3,0,0,3,11,0]
private def accepted : List ℕ:=[45841,45953,46049,46273,46289,46337]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2865+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2865 {b : ℕ} (lo : 45841≤b) (hi : b<46353) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2865,by omega⟩
  have eq : 16*(2865+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45841
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45953
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46049
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46273
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46289
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46337
#print axioms conicRange2865
end PrimeQuartic191889.AllSmall
