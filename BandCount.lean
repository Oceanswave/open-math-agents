import BandBridge

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem low_band_count (w j k : ℕ) (pos : 0<w) (small : k≤7)
    (low : (j+1)*w+2≤112470414) :
    ((range w).filter (fun i => OMA.S_oeis_a121571.Rep (240*(j*w+i+2)+(145+k)))).card =
       (chunk w weights k j).bitIndices.length := by
  let word := chunk w weights k j
  have isWord : word=segment w (whole weights k) j := chunk_correct w pos weights k j
  have correspondence (i : ℕ) (hi : i<w) :
      OMA.S_oeis_a121571.Rep (240*(j*w+i+2)+(145+k)) ↔ word.testBit i=true := by
    have lim : j*w+i+2<112470414 := by rw [Nat.add_mul,one_mul] at low;omega
    rw [low_prefix (145+k) (j*w+i+2) (by omega) lim]
    simp only [Nat.add_sub_cancel,show 145+k-145=k by omega,show 2≤j*w+i+2 by omega,true_and]
    have bounded : j*w+i≤340250525752/240 := by omega
    rw [row_reverse _ _ _ bounded,rows_whole _ _ _ _ bounded,isWord,segment_bit]
    simp only [weights,decide_eq_true hi,Bool.true_and]
  change _=word.bitIndices.length
  rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word))]
  apply congrArg Finset.card
  ext i
  rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
  by_cases hi : i<w
  · simp only [hi,true_and,correspondence i hi]
  · simp [hi,isWord,segment_bit]

/-- Weights beyond the high end of a word contribute no set bits in it. -/
theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand
