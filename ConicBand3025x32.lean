import WiderConicSearch
import LowValue48449
import LowValue48481
import LowValue48497
import LowValue48593
import LowValue48673
import LowValue48817
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[29,3,7,0,3,0,0,3,13,5,3,31,0,3,5,127,3,0,181,3,83,13,3,7,5,3,0,47,3,5,7,3]
private def accepted : List ℕ:=[48449,48481,48497,48593,48673,48817]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3025+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3025 {b : ℕ} (lo : 48401≤b) (hi : b<48913) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3025,by omega⟩
  have eq : 16*(3025+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48449
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48481
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48497
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48593
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48673
  · exact PowerfulEuclid.Cube.Primitive.Masks.low48817
#print axioms conicRange3025
end PrimeQuartic191889.AllSmall
