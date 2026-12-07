import WiderConicSearch
import LowValue53057
import LowValue53089
import LowValue53201
import LowValue53233
import LowValue53281
import LowValue53329
import LowValue53377
import LowValue53441
import LowValue53489
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[11,3,29,0,3,0,5,3,7,23,3,5,0,3,0,7,3,0,223,3,0,5,3,0,107,3,5,0,3,7,0,3]
private def accepted : List ℕ:=[53057,53089,53201,53233,53281,53329,53377,53441,53489]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3313+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3313 {b : ℕ} (lo : 53009≤b) (hi : b<53521) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3313,by omega⟩
  have eq : 16*(3313+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53057
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53089
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53201
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53233
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53281
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53329
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53377
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53441
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53489
#print axioms conicRange3313
end PrimeQuartic191889.AllSmall
