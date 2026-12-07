import WiderConicSearch
import LowValue40241
import LowValue40289
import LowValue40433
import LowValue40529
import LowValue40577
import LowValue40609
import LowValue40673
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,5,0,3,23,0,3,61,11,3,7,5,3,13,0,3,5,7,3,11,0,3,47,0,3,0,5,3,109,0,3,5]
private def accepted : List ℕ:=[40241,40289,40433,40529,40577,40609,40673]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2513+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2513 {b : ℕ} (lo : 40209≤b) (hi : b<40721) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2513,by omega⟩
  have eq : 16*(2513+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40241
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40289
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40433
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40529
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40577
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40609
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40673
#print axioms conicRange2513
end PrimeQuartic191889.AllSmall
