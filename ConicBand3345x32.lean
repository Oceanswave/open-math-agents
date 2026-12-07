import WiderConicSearch
import LowValue53569
import LowValue53617
import LowValue53633
import LowValue53681
import LowValue53777
import LowValue53857
import LowValue53873
import LowValue54001
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[13,11,3,0,5,3,0,0,3,5,0,3,11,13,3,37,0,3,7,5,3,0,0,3,5,7,3,163,29,3,0,19]
private def accepted : List ℕ:=[53569,53617,53633,53681,53777,53857,53873,54001]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3345+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3345 {b : ℕ} (lo : 53521≤b) (hi : b<54033) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3345,by omega⟩
  have eq : 16*(3345+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53569
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53617
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53633
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53681
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53777
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53857
  · exact PowerfulEuclid.Cube.Primitive.Masks.low53873
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54001
#print axioms conicRange3345
end PrimeQuartic191889.AllSmall
