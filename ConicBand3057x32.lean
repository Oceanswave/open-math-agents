import WiderConicSearch
import LowValue48913
import LowValue48929
import LowValue49009
import LowValue49057
import LowValue49121
import LowValue49169
import LowValue49201
import LowValue49249
import LowValue49297
import LowValue49393
import LowValue49409
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,0,3,11,43,3,0,5,3,0,31,3,5,0,3,13,0,3,0,7,3,0,5,3,0,11,3,5,13,3,0,0]
private def accepted : List ℕ:=[48913,48929,49009,49057,49121,49169,49201,49249,49297,49393,49409]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3057+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3057 {b : ℕ} (lo : 48913≤b) (hi : b<49425) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3057,by omega⟩
  have eq : 16*(3057+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48913
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48929
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49009
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49057
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49121
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49169
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49201
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49249
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49297
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49393
  · exact PowerfulEuclid.Cube.Primitive.Masks.low49409
#print axioms conicRange3057
end PrimeQuartic191889.AllSmall
