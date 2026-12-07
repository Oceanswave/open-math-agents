import WiderConicSearch
import LowValue32113
import LowValue32257
import LowValue32321
import LowValue32353
import LowValue32369
import LowValue32401
import LowValue32497
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[101,103,3,5,7,3,0,19,3,29,23,3,31,5,3,0,59,3,5,0,3,0,0,3,0,7,3,37,5,3,0,13]
private def accepted : List ℕ:=[32113,32257,32321,32353,32369,32401,32497]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2001+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2001 {b : ℕ} (lo : 32017≤b) (hi : b<32529) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2001,by omega⟩
  have eq : 16*(2001+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32113
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32257
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32321
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32353
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32369
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32401
  · exact PowerfulEuclid.Cube.Primitive.Masks.low32497
#print axioms conicRange2001
end PrimeQuartic191889.AllSmall
