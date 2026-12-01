import OMAReductions.R_oeis_a356037_R2

/-!
Credit: @Oceanswave
A bit at index n records an explicit sum of tetrahedral numbers. Adding a layer
shifts all represented sums by each allowed tetrahedral number and takes their union.
The two interval checks use Lean kernel reduction. The bands extend by the
Salzer–Levine overlap argument formalized in the parent reduction.
-/

namespace PollockCertificate
open Finset

def Repr (d n : ℕ) := ∃ v : Fin d → ℕ, ∑ i, (v i).choose 3 = n

def tetra (k : ℕ) : ℕ := (k*(k-1)/2)*(k-2)/3

theorem tetra_eq (k : ℕ) : tetra k = k.choose 3 := by
  have two : k*(k-1)/2 = k.choose 2 := by
    have h := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right] at h
    change k.choose 2 * 2 = k*(k-1) at h
    rw [← h]
    omega
  have h := Nat.choose_succ_right_eq k 2
  change k.choose 3 * 3 = k.choose 2 * (k - 2) at h
  rw [tetra,two,← h]
  omega

theorem extend {d n : ℕ} (h : Repr d n) (k : ℕ) : Repr (d+1) (tetra k + n) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨Fin.cons k v, by rw [Fin.sum_univ_succ]; simpa [tetra_eq] using congrArg (k.choose 3 + ·) hv⟩

def addLayer (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addLayer bits k ||| (bits <<< tetra k)

theorem layer_sound {d bits : ℕ} (sound : ∀ i, bits.testBit i = true → Repr d i)
    (k n : ℕ) (hit : (addLayer bits k).testBit n = true) : Repr (d+1) n := by
  induction k with
  | zero => simp [addLayer] at hit
  | succ k ih =>
    rw [addLayer,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with prev | new
    · exact ih prev
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at new
      have le := of_decide_eq_true new.1
      simpa [Nat.add_sub_of_le le] using extend (sound _ new.2) k

theorem zero_sound (i : ℕ) (h : Nat.testBit 1 i = true) : Repr 0 i := by
  obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  exact ⟨Fin.elim0, by simp⟩
end PollockCertificate

namespace PollockCertificate


def slice (bits start width shift : ℕ) : ℕ :=
  if shift ≤ start then (bits >>> (start-shift)) % 2^width
  else if shift < start+width then (bits % 2^(width-(shift-start))) <<< (shift-start)
  else 0

theorem slice_sound {d bits : ℕ} (sound : ∀ i, bits.testBit i = true → Repr d i)
    (start width k i : ℕ) (hit : (slice bits start width (tetra k)).testBit i = true) :
    Repr (d+1) (start+i) := by
  by_cases lo : tetra k ≤ start
  · simp only [slice,lo,if_true,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true] at hit
    have h := extend (sound _ hit.2) k
    convert h using 1; omega
  · by_cases hi : tetra k < start+width
    · simp only [slice,lo,if_false,hi,if_true,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
        Bool.and_eq_true,decide_eq_true_eq] at hit
      have h := extend (sound _ hit.2.2) k
      convert h using 1; omega
    · simp [slice,lo,hi] at hit

def window (bits start width : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => window bits start width k ||| slice bits start width (tetra k)

theorem window_sound {d bits : ℕ} (sound : ∀ i, bits.testBit i = true → Repr d i)
    (start width k i : ℕ) (hit : (window bits start width k).testBit i = true) :
    Repr (d+1) (start+i) := by
  induction k with
  | zero => simp [window] at hit
  | succ k ih =>
    rw [window,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim ih (slice_sound sound start width k i)

def threeBits := addLayer (addLayer (addLayer 1 161) 231) 381

/- Checking one output window at a time bounds the size of intermediate bitsets. -/
set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
theorem covered_window (b : ℕ) (hb : b < 13) :
    window threeBits (343868+b*1896626) 1896626 536 = 2^1896626-1 := by
  interval_cases b <;> decide +kernel

def smallBits := addLayer (addLayer (addLayer (addLayer (addLayer 1 26) 36) 57) 86) 130

set_option maxRecDepth 2000 in
theorem five_start : smallBits % 2^343868 = 2^343868-1 := by decide +kernel
end PollockCertificate

namespace PollockCertificate

theorem four_in_band {n : ℕ} (lo : 343868 ≤ n) (hi : n ≤ 25000000) : Repr 4 n := by
  let b := (n-343868)/1896626
  let i := (n-343868)%1896626
  have hb : b < 13 := by dsimp [b]; omega
  have hi' : i < 1896626 := Nat.mod_lt _ (by decide)
  have hit : (window threeBits (343868+b*1896626) 1896626 536).testBit i = true := by
    rw [covered_window b hb,Nat.testBit_two_pow_sub_one,decide_eq_true hi']
  have sound := window_sound (layer_sound (layer_sound (layer_sound zero_sound 161) 231) 381)
    (343868+b*1896626) 1896626 536 i hit
  have sum : 343868+b*1896626+i=n := by dsimp [b,i]; omega
  rwa [sum] at sound

theorem small_five {n : ℕ} (h : n < 343868) : Repr 5 n := by
  apply layer_sound (layer_sound (layer_sound (layer_sound (layer_sound zero_sound 26) 36) 57) 86) 130
  change smallBits.testBit n = true
  have hit := congrArg (fun bits : ℕ => bits.testBit n) five_start
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.true_and] using hit

end PollockCertificate

theorem OMA.solution : OMA.R_oeis_a356037_R2.H1 :=
  ⟨fun _ => PollockCertificate.small_five, fun _ => PollockCertificate.four_in_band⟩

/-- Every integer in this range satisfies the original five-summand assertion. -/
theorem PollockCertificate.finite_five {n : ℕ} (h : n ≤ 57732361271) :
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n :=
  OMA.R_oeis_a356037_R2.finite_range
    ⟨fun _ => PollockCertificate.small_five, fun _ => PollockCertificate.four_in_band⟩ h
