import WiderConicSearch
import LowValue46369
import LowValue46513
import LowValue46769
import LowValue46801
import LowValue46817
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,0,5,3,7,59,3,5,53,3,0,7,3,101,47,3,127,5,3,13,11,3,5,19,3,7,0,3,0,0,3,11]
private def accepted : List ℕ:=[46369,46513,46769,46801,46817]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2897+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2897 {b : ℕ} (lo : 46353≤b) (hi : b<46865) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2897,by omega⟩
  have eq : 16*(2897+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46369
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46513
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46769
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46801
  · exact PowerfulEuclid.Cube.Primitive.Masks.low46817
#print axioms conicRange2897
end PrimeQuartic191889.AllSmall
