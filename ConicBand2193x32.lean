import WiderConicSearch
import LowValue35089
import LowValue35137
import LowValue35153
import LowValue35201
import LowValue35281
import LowValue35377
import LowValue35393
import LowValue35521
import LowValue35537
import LowValue35569
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[0,5,3,0,0,3,5,0,3,11,101,3,0,47,3,7,5,3,0,0,3,5,7,3,19,23,3,0,0,3,0,5]
private def accepted : List ℕ:=[35089,35137,35153,35201,35281,35377,35393,35521,35537,35569]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2193+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2193 {b : ℕ} (lo : 35089≤b) (hi : b<35601) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2193,by omega⟩
  have eq : 16*(2193+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35089
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35137
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35153
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35201
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35281
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35377
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35393
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35521
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35537
  · exact PowerfulEuclid.Cube.Primitive.Masks.low35569
#print axioms conicRange2193
end PrimeQuartic191889.AllSmall
