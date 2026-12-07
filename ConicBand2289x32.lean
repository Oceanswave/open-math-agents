import WiderConicSearch
import LowValue36721
import LowValue36737
import LowValue36833
import LowValue36913
import LowValue36929
import LowValue37057
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[5,11,3,7,19,3,0,0,3,83,5,3,11,0,3,5,13,3,0,0,3,23,103,3,7,5,3,0,131,3,5,7]
private def accepted : List ℕ:=[36721,36737,36833,36913,36929,37057]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2289+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2289 {b : ℕ} (lo : 36625≤b) (hi : b<37137) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2289,by omega⟩
  have eq : 16*(2289+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36721
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36737
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36833
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36913
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36929
  · exact PowerfulEuclid.Cube.Primitive.Masks.low37057
#print axioms conicRange2289
end PrimeQuartic191889.AllSmall
