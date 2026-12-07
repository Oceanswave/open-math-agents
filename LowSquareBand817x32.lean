import LowValue13073
import LowValue13121
import LowValue13217
import LowValue13249
import LowValue13297
import LowValue13313
import LowValue13441
import LowValue13457
import LowValue13537
import LowValue13553
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[0,3,5,0,3,7,13,3,43,0,3,0,5,3,0,0,3,5,31,3,59,11,3,0,0,3,7,5,3,0,0,3]
private def accepted : List ℕ:=[13073,13121,13217,13249,13297,13313,13441,13457,13537,13553]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(817+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange817 {b : ℕ} (lo : 13073≤b) (hi : b<13585) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-817,by omega⟩
  have eq : 16*(817+i.val)+1=b:=by dsimp [i];omega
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
  · exact low13073
  · exact low13121
  · exact low13217
  · exact low13249
  · exact low13297
  · exact low13313
  · exact low13441
  · exact low13457
  · exact low13537
  · exact low13553
end PowerfulEuclid.Cube.Primitive.Masks
