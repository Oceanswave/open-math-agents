import LowValue13633
import LowValue13649
import LowValue13681
import LowValue13697
import LowValue13729
import LowValue13841
import LowValue13873
import LowValue13921
import LowValue14033
import LowValue14081
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[5,7,3,0,0,3,0,0,3,0,5,3,23,13,3,5,0,3,0,19,3,0,7,3,61,5,3,107,0,3,5,0]
private def accepted : List ℕ:=[13633,13649,13681,13697,13729,13841,13873,13921,14033,14081]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(849+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange849 {b : ℕ} (lo : 13585≤b) (hi : b<14097) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-849,by omega⟩
  have eq : 16*(849+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low13633
  · exact low13649
  · exact low13681
  · exact low13697
  · exact low13729
  · exact low13841
  · exact low13873
  · exact low13921
  · exact low14033
  · exact low14081
end PowerfulEuclid.Cube.Primitive.Masks
