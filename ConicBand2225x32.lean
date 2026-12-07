import WiderConicSearch
import LowValue35617
import LowValue35729
import LowValue35809
import LowValue35921
import LowValue35969
import LowValue36017
import LowValue36097
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,0,13,3,5,31,3,71,0,3,11,7,3,0,5,3,23,29,3,5,0,3,157,0,3,7,0,3,13,5,3,0]
private def accepted : List ℕ:=[35617,35729,35809,35921,35969,36017,36097]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2225+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2225 {b : ℕ} (lo : 35601≤b) (hi : b<36113) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2225,by omega⟩
  have eq : 16*(2225+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35617
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35729
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35809
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35921
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35969
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36017
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36097
#print axioms conicRange2225
end PrimeQuartic191889.AllSmall
