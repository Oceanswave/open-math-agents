import WiderConicSearch
import LowValue37201
import LowValue37217
import LowValue37313
import LowValue37361
import LowValue37409
import LowValue37441
import LowValue37489
import LowValue37537
import LowValue37633
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,53,11,3,0,0,3,193,5,3,13,0,3,5,0,3,61,0,3,0,7,3,0,5,3,0,47,3,5,19,3,0]
private def accepted : List ℕ:=[37201,37217,37313,37361,37409,37441,37489,37537,37633]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2321+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2321 {b : ℕ} (lo : 37137≤b) (hi : b<37649) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2321,by omega⟩
  have eq : 16*(2321+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37201
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37217
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37313
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37361
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37409
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37441
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37489
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37537
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37633
#print axioms conicRange2321
end PrimeQuartic191889.AllSmall
