import SplitExact
namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWide PrimeFourthBand PrimeFourthWindows PrimeFourthChunks FullCountInput

def ending (j s w : ℕ) := capWord (rawLow j s w).2 w

private theorem first_bit {j s w i : ℕ} (sp : 0 < s) (half : w ≤ s) (low : i < s) :
    (firstPart j s w).testBit i=(whole inputs.reverse j).testBit i := by
  have eq := table_bit (k:=j) sp half (show i < s+w by omega) (le_refl j) inputs.reverse
  change probe s (rawLow j s w) i=_ at eq
  simpa only [firstPart,cap_bit,decide_eq_true low,Bool.and_true,probe,if_pos low] using
    (show (capWord (rawLow j s w).1 s).testBit i=(whole inputs.reverse j).testBit i by rw [cap_bit];simpa [probe,low] using eq)

private theorem end_bit {j s w i : ℕ} (sp : 0 < s) (half : w ≤ s) (low : i < w) :
    (ending j s w).testBit i=(whole inputs.reverse j).testBit (s+i) := by
  have eq := table_bit (k:=j) sp half (show s+i < s+w by omega) (le_refl j) inputs.reverse
  change probe s (rawLow j s w) (s+i)=_ at eq
  rw [ending,cap_bit]
  simpa [probe,low,show ¬s+i < s by omega] using eq

theorem first_split {j s w u v : ℕ} (sz : u+v=s) (up : 0 < u) (uv : v ≤ u) (half : w ≤ s)
    (reasonable : s < 4294967295) :
    ones s (firstPart j s w)=ones u (firstPart j u v)+ones v (ending j u v) := by
  have fit : firstPart j s w < 2^s := cap_fit _ _
  have h : ones (u+v) (firstPart j s w)=ones u (firstPart j u v)+ones v (ending j u v) := by
    apply add_pop (by omega) (by simpa only [sz] using fit) (cap_fit _ _) (cap_fit _ _)
    · intro i lo
      exact (first_bit (j:=j) (by omega : 0 < s) half (by omega : i < s)).trans (first_bit up uv lo).symm
    · intro i lo
      exact (first_bit (j:=j) (by omega : 0 < s) half (by omega : u+i < s)).trans (end_bit up uv lo).symm
  simpa only [sz] using h
end PrimeFourthUniversal.Cross

