import WiderConicSearch
import LowValue52513
import LowValue52529
import LowValue52561
import LowValue52609
import LowValue52673
import LowValue52721
import LowValue52769
import LowValue52817
import LowValue52849
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,0,0,3,0,7,3,0,5,3,11,0,3,5,0,3,71,0,3,7,0,3,0,5,3,13,7,3,5,211,3,197]
private def accepted : List ℕ:=[52513,52529,52561,52609,52673,52721,52769,52817,52849]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3281+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3281 {b : ℕ} (lo : 52497≤b) (hi : b<53009) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3281,by omega⟩
  have eq : 16*(3281+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52513
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52529
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52561
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52609
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52673
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52721
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52769
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52817
  · exact PowerfulEuclid.Cube.Primitive.Masks.low52849
#print axioms conicRange3281
end PrimeQuartic191889.AllSmall
