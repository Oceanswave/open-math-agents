import LowValue11617
import LowValue11633
import LowValue11681
import LowValue11777
import LowValue11953
import LowValue11969
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[83,3,23,5,3,0,0,3,5,0,3,13,37,3,19,0,3,7,5,3,71,31,3,5,7,3,0,0,3,11,61,3]
private def accepted : List ℕ:=[11617,11633,11681,11777,11953,11969]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(721+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange721 {b : ℕ} (lo : 11537≤b) (hi : b<12049) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-721,by omega⟩
  have eq : 16*(721+i.val)+1=b:=by dsimp [i];omega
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
  · exact low11617
  · exact low11633
  · exact low11681
  · exact low11777
  · exact low11953
  · exact low11969
end PowerfulEuclid.Cube.Primitive.Masks
