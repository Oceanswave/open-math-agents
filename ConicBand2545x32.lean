import WiderConicSearch
import LowValue40801
import LowValue40849
import LowValue40897
import LowValue40961
import LowValue40993
import LowValue41057
import LowValue41089
import LowValue41201
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[43,3,83,59,3,0,7,3,0,5,3,0,163,3,5,0,3,0,23,3,7,0,3,0,5,3,31,7,3,5,0,3]
private def accepted : List ℕ:=[40801,40849,40897,40961,40993,41057,41089,41201]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2545+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2545 {b : ℕ} (lo : 40721≤b) (hi : b<41233) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2545,by omega⟩
  have eq : 16*(2545+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40801
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40849
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40897
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40961
  · exact PowerfulEuclid.Cube.Primitive.Masks.low40993
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41057
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41089
  · exact PowerfulEuclid.Cube.Primitive.Masks.low41201
#print axioms conicRange2545
end PrimeQuartic191889.AllSmall
