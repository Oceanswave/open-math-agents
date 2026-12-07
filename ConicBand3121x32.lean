import WiderConicSearch
import LowValue49937
import LowValue50033
import LowValue50129
import LowValue50177
import LowValue50273
import LowValue50321
import LowValue50417
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,3,107,5,3,11,0,3,5,61,3,7,0,3,103,0,3,23,5,3,29,0,3,5,0,3,43,11,3,13,0,3]
private def accepted : List ℕ:=[49937,50033,50129,50177,50273,50321,50417]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3121+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3121 {b : ℕ} (lo : 49937≤b) (hi : b<50449) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3121,by omega⟩
  have eq : 16*(3121+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49937
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50033
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50129
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50177
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50273
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50321
  · exact PowerfulEuclid.Cube.Primitive.Masks.low50417
#print axioms conicRange3121
end PrimeQuartic191889.AllSmall
