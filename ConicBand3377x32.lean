import WiderConicSearch
import LowValue54049
import LowValue54161
import LowValue54193
import LowValue54401
import LowValue54449
import LowValue54497
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,0,5,3,47,53,3,5,0,3,0,151,3,11,7,3,233,5,3,67,13,3,5,0,3,29,0,3,7,0,3,31]
private def accepted : List ℕ:=[54049,54161,54193,54401,54449,54497]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3377+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3377 {b : ℕ} (lo : 54033≤b) (hi : b<54545) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3377,by omega⟩
  have eq : 16*(3377+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54049
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54161
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54193
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54401
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54449
  · exact PowerfulEuclid.Cube.Primitive.Masks.low54497
#print axioms conicRange3377
end PrimeQuartic191889.AllSmall
