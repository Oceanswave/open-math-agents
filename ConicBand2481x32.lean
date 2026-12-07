import WiderConicSearch
import LowValue39761
import LowValue39841
import LowValue39857
import LowValue39889
import LowValue39937
import LowValue39953
import LowValue40129
import LowValue40177
import LowValue40193
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[7,151,3,5,0,3,13,7,3,0,0,3,0,5,3,0,0,3,5,13,3,7,29,3,149,101,3,0,5,3,0,0]
private def accepted : List ℕ:=[39761,39841,39857,39889,39937,39953,40129,40177,40193]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2481+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2481 {b : ℕ} (lo : 39697≤b) (hi : b<40209) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2481,by omega⟩
  have eq : 16*(2481+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39761
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39841
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39857
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39889
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39937
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39953
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40129
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40177
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40193
#print axioms conicRange2481
end PrimeQuartic191889.AllSmall
