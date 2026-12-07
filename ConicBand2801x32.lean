import WiderConicSearch
import LowValue44977
import LowValue45041
import LowValue45121
import LowValue45137
import LowValue45169
import LowValue45233
import LowValue45281
import LowValue45313
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,107,7,3,37,19,3,179,5,3,0,13,3,5,0,3,7,11,3,0,0,3,0,5,3,103,0,3,5,0,3,0]
private def accepted : List ℕ:=[44977,45041,45121,45137,45169,45233,45281,45313]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2801+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2801 {b : ℕ} (lo : 44817≤b) (hi : b<45329) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2801,by omega⟩
  have eq : 16*(2801+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low44977
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45041
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45121
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45137
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45169
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45233
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45281
  · exact PowerfulEuclid.Cube.Primitive.Masks.low45313
#print axioms conicRange2801
end PrimeQuartic191889.AllSmall
