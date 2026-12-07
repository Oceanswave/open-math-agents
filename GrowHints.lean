import GrowSeed
import EightSeed
import ExtraSeed
namespace PrimeFourthCover.Grow
open Finset PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide
def entries (s : Table) : List (ℕ×Span) := (List.range s.length).flatMap fun k => (row s k).map fun b => (k,b)
theorem has_entry {s : Table} {k : ℕ} {b : Span} (mem : b∈row s k) : (k,b)∈entries s := by
  have bounds : k<s.length := by
    by_contra! no
    simp [row,List.getElem?_eq_none no] at mem
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr bounds,List.mem_map.mpr ⟨b,mem,rfl⟩⟩
theorem whole_of_set (ps : List ℕ) (nd : ps.Nodup) (k q : ℕ)
    (known : ∃ T ⊆ ps.toFinset, T.card=k ∧ ∑ p∈T, PrimeFourthCover.W p=q) :
    (whole (ps.map (fun p => p^4/240)) k).testBit q=true := by
  rw [←rows_whole q ps k q le_rfl]
  exact (row_spec q ps nd k q le_rfl).mpr known
def h52 : Table := [[],[],[],[],[],[],[],[],[(15976560,31999999)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(142836280,158859719)]]
def w52 : List ℕ := [18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
theorem known52 : Valid w52 h52 := by
  intro k b mem q lo hi
  have ent := has_entry mem
  have list_ : entries h52=[(8,15976560,31999999),(44,142836280,158859719)] := by decide +kernel
  rw [list_] at ent
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ent
  have ds : w52=PrimeFourthCover.seedPrimes.map (fun t => t^4/240) := by decide +kernel
  rw [ds]
  rcases ent with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.seed_reach q lo hi
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.seed_complement q lo hi
def h64 : Table := [[],[],[],[],[],[],[],[],[],[(82015052,159999999)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(395077637,473062584)]]
def w64 : List ℕ := [50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
theorem known64 : Valid w64 h64 := by
  intro k b mem q lo hi
  have ent := has_entry mem
  have list_ : entries h64=[(9,82015052,159999999),(55,395077637,473062584)] := by decide +kernel
  rw [list_] at ent
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ent
  have ds : w64=PrimeFourthCover.Extra.seedPrimes.map (fun t => t^4/240) := by decide +kernel
  rw [ds]
  rcases ent with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.Extra.seed_reach q lo hi
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.Extra.seed_complement q lo hi
def h80 : Table := [[],[],[],[],[],[],[],[],[(15976560,369999999)]]
def w80 : List ℕ := [143779788, 130893217, 128423603, 116595554, 107737340, 103502487, 95408521, 89656928, 85969737, 80653661, 75588028, 69209634, 64697512, 61814515, 60409697, 53741324, 50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
theorem known80 : Valid w80 h80 := by
  intro k b mem q lo hi
  have ent := has_entry mem
  have list_ : entries h80=[(8,15976560,369999999)] := by decide +kernel
  rw [list_] at ent
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ent
  have ds : w80=PrimeFourthCover.Eight.seedPrimes.map (fun t => t^4/240) := by decide +kernel
  rw [ds]
  rcases ent with ⟨rfl,rfl⟩
  · apply whole_of_set _ (by decide +kernel)
    exact PrimeFourthCover.Eight.seed_reach q lo hi
end PrimeFourthCover.Grow
