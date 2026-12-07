import WiderConicSearch
import LowValue42257
import LowValue42337
import LowValue42353
import LowValue42433
import LowValue42577
import LowValue42641
import LowValue42689
import LowValue42737
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,3,13,5,3,0,0,3,5,109,3,0,11,3,23,7,3,71,5,3,0,191,3,5,0,3,139,0,3,7,0,3]
private def accepted : List ℕ:=[42257,42337,42353,42433,42577,42641,42689,42737]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2641+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2641 {b : ℕ} (lo : 42257≤b) (hi : b<42769) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2641,by omega⟩
  have eq : 16*(2641+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42257
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42337
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42353
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42433
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42577
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42641
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42689
  · exact PowerfulEuclid.Cube.Primitive.Masks.low42737
#print axioms conicRange2641
end PrimeQuartic191889.AllSmall
