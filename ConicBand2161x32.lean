import WiderConicSearch
import LowValue34673
import LowValue34721
import LowValue34849
import LowValue34897
import LowValue34913
import LowValue34961
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[71,3,53,5,3,7,0,3,5,0,3,23,7,3,13,37,3,0,5,3,0,0,3,5,0,3,7,13,3,67,11,3]
private def accepted : List ℕ:=[34673,34721,34849,34897,34913,34961]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2161+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2161 {b : ℕ} (lo : 34577≤b) (hi : b<35089) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2161,by omega⟩
  have eq : 16*(2161+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34673
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34721
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34849
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34897
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34913
  · exact PowerfulEuclid.Cube.Primitive.Masks.low34961
#print axioms conicRange2161
end PrimeQuartic191889.AllSmall
