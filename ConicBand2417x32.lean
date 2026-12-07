import WiderConicSearch
import LowValue38737
import LowValue38833
import LowValue38897
import LowValue38977
import LowValue38993
import LowValue39041
import LowValue39073
import LowValue39089
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def ws : Array ℕ:=#[3,7,5,3,0,11,3,5,7,3,0,53,3,59,0,3,11,5,3,0,0,3,5,0,3,0,0,3,19,7,3,13]
private def accepted : List ℕ:=[38737,38833,38897,38977,38993,39041,39073,39089]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(2417+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange2417 {b : ℕ} (lo : 38673≤b) (hi : b<39185) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-2417,by omega⟩
  have eq : 16*(2417+i.val)+1=b:=by dsimp [i];omega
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
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38737
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38833
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38897
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38977
  · exact PowerfulEuclid.Cube.Primitive.Masks.low38993
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39041
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39073
  · exact PowerfulEuclid.Cube.Primitive.Masks.low39089
#print axioms conicRange2417
end PrimeQuartic191889.AllSmall
