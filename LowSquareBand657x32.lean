import LowValue10513
import LowValue10529
import LowValue10657
import LowValue10753
import LowValue10897
import LowValue10961
import LowValue10993
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def ws : Array ℕ:=#[0,0,3,59,7,3,103,5,3,0,13,3,5,71,3,0,11,3,7,29,3,19,5,3,0,7,3,5,0,3,0,101]
private def accepted : List ℕ:=[10513,10529,10657,10753,10897,10961,10993]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem casesOk : ∀ i : Fin 32, let d:=16*(657+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem lowRange657 {b : ℕ} (lo : 10513≤b) (hi : b<11025) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-657,by omega⟩
  have eq : 16*(657+i.val)+1=b:=by dsimp [i];omega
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
  · exact low10513
  · exact low10529
  · exact low10657
  · exact low10753
  · exact low10897
  · exact low10961
  · exact low10993
end PowerfulEuclid.Cube.Primitive.Masks
