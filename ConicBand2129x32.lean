import WiderConicSearch
import LowValue34129
import LowValue34241
import LowValue34273
import LowValue34289
import LowValue34337
import LowValue34369
import LowValue34513
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,173,7,3,0,5,3,11,31,3,5,0,3,0,0,3,7,0,3,0,5,3,127,7,3,5,29,3,0,11,3,19]
private def accepted : List ℕ:=[34129,34241,34273,34289,34337,34369,34513]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2129+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2129 {b : ℕ} (lo : 34065≤b) (hi : b<34577) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2129,by omega⟩
  have eq : 16*(2129+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34129
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34241
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34273
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34289
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34337
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34369
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34513
#print axioms conicRange2129
end PrimeQuartic191889.AllSmall
