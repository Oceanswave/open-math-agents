import WiderConicSearch
import LowValue39217
import LowValue39233
import LowValue39313
import LowValue39409
import LowValue39521
import LowValue39569
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[5,3,0,0,3,5,11,3,0,67,3,7,13,3,0,5,3,11,7,3,5,0,3,37,0,3,199,173,3,31,5,3]
private def accepted : List ℕ:=[39217,39233,39313,39409,39521,39569]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2449+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2449 {b : ℕ} (lo : 39185≤b) (hi : b<39697) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2449,by omega⟩
  have eq : 16*(2449+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39217
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39233
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39313
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39409
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39521
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39569
#print axioms conicRange2449
end PrimeQuartic191889.AllSmall
