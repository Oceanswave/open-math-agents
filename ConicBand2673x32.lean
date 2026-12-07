import WiderConicSearch
import LowValue42881
import LowValue42929
import LowValue42961
import LowValue43009
import LowValue43201
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[19,5,3,47,7,3,5,0,3,13,0,3,0,11,3,0,5,3,7,19,3,5,13,3,11,7,3,0,23,3,61,5]
private def accepted : List ℕ:=[42881,42929,42961,43009,43201]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2673+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2673 {b : ℕ} (lo : 42769≤b) (hi : b<43281) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2673,by omega⟩
  have eq : 16*(2673+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42881
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42929
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42961
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43009
  · exact PowerfulEuclid.Cube.Primitive.Masks.low43201
#print axioms conicRange2673
end PrimeQuartic191889.AllSmall
