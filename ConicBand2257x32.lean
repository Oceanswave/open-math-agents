import WiderConicSearch
import LowValue36161
import LowValue36193
import LowValue36209
import LowValue36241
import LowValue36353
import LowValue36401
import LowValue36433
import LowValue36497
import LowValue36529
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[7,3,5,0,3,0,0,3,0,13,3,11,5,3,7,0,3,5,0,3,0,7,3,191,0,3,0,5,3,79,23,3]
private def accepted : List ℕ:=[36161,36193,36209,36241,36353,36401,36433,36497,36529]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2257+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2257 {b : ℕ} (lo : 36113≤b) (hi : b<36625) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2257,by omega⟩
  have eq : 16*(2257+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36161
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36193
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36209
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36241
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36353
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36401
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36433
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36497
  · exact PowerfulEuclid.Cube.Primitive.Masks.low36529
#print axioms conicRange2257
end PrimeQuartic191889.AllSmall
