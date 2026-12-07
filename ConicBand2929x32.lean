import WiderConicSearch
import LowValue46993
import LowValue47041
import LowValue47057
import LowValue47137
import LowValue47297
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[5,3,23,43,3,5,151,3,0,29,3,0,0,3,7,5,3,0,61,3,5,7,3,149,37,3,13,0,3,19,5,3]
private def accepted : List ℕ:=[46993,47041,47057,47137,47297]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2929+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2929 {b : ℕ} (lo : 46865≤b) (hi : b<47377) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2929,by omega⟩
  have eq : 16*(2929+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46993
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47041
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47057
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47137
  · exact PowerfulEuclid.Cube.Primitive.Masks.low47297
#print axioms conicRange2929
end PrimeQuartic191889.AllSmall
