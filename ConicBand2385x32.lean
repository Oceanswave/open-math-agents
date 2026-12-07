import WiderConicSearch
import LowValue38177
import LowValue38273
import LowValue38321
import LowValue38417
import LowValue38449
import LowValue38497
import LowValue38561
import LowValue38593
import LowValue38609
import LowValue38641
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[31,0,3,19,5,3,67,0,3,5,0,3,7,37,3,11,0,3,0,5,3,0,19,3,5,0,3,0,0,3,0,29]
private def accepted : List ℕ:=[38177,38273,38321,38417,38449,38497,38561,38593,38609,38641]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2385+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2385 {b : ℕ} (lo : 38161≤b) (hi : b<38673) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2385,by omega⟩
  have eq : 16*(2385+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38177
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38273
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38321
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38417
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38449
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38497
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38561
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38593
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38609
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38641
#print axioms conicRange2385
end PrimeQuartic191889.AllSmall
