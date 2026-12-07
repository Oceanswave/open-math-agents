import WiderConicSearch
import LowValue52081
import LowValue52177
import LowValue52289
import LowValue52321
import LowValue52369
import LowValue52433
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[5,149,3,61,23,3,0,59,3,7,5,3,0,19,3,5,7,3,13,0,3,0,199,3,0,5,3,23,0,3,5,11]
private def accepted : List ℕ:=[52081,52177,52289,52321,52369,52433]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3249+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3249 {b : ℕ} (lo : 51985≤b) (hi : b<52497) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3249,by omega⟩
  have eq : 16*(3249+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52081
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52177
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52289
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52321
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52369
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52433
#print axioms conicRange3249
end PrimeQuartic191889.AllSmall
