import RotatedReturnProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Swaps.Distortion

theorem reads_profile {s:ℕ→Bool} {b d M:ℕ} {k h:ℤ}
    (all_:∀t≤d,subcounts (zeroPrefix s) b t=profile k M h t):
    reads s b (profileWord k M h d):=by
  intro i fit
  have lt:i<d:=by simpa [profileWord] using fit
  simp only [profileWord,List.getElem_ofFn]
  have diff:=zero_delta s b i
  rw [all_ (i+1) (by omega),all_ i lt.le] at diff
  push_cast at diff
  change s (b+i)=decide (profile k M h ((i:ℤ)+1)=profile k M h i)
  cases eq:s (b+i)
  · rw [eq] at diff
    simp only [Bool.false_eq_true,if_false] at diff
    simp [show profile k M h ((i:ℤ)+1)≠profile k M h i by omega]
  · rw [eq] at diff
    simp only [if_true] at diff
    simp [show profile k M h ((i:ℤ)+1)=profile k M h i by omega]

theorem shifted_digit (k M h d i:ℤ):profileDigit k M (h+d*k) i=profileDigit k M h (d+i):=by
  unfold profileDigit profile
  congr 2 <;>ring_nf

theorem profile_join {k h v:ℤ} {M d e:ℕ} (mp:0 < M)
    (match_:v≡h+(d:ℤ)*k [ZMOD (M:ℤ)]):
    profileWord k M h (d+e)=profileWord k M h d++profileWord k M v e:=by
  apply List.ext_getElem
  · simp [profileWord]
  · intro i left _
    by_cases early:i<d
    · rw [List.getElem_append_left (by simpa [profileWord] using early)]
      simp [profileWord]
    · rw [List.getElem_append_right (by simpa [profileWord] using (Nat.le_of_not_gt early))]
      simp only [profileWord,List.getElem_ofFn,List.length_ofFn]
      rw [profile_digit_congr (by exact_mod_cast mp) match_,shifted_digit]
      congr 1
      rw [Nat.cast_sub (by omega : d ≤ i)]
      ring

theorem actual_profile_matrix {s:ℕ→Bool} {b d M:ℕ} {k h:ℤ}
    (all_:∀t≤d,subcounts (zeroPrefix s) b t=profile k M h t):
    digitsMatrix s b d=matrixWord (profileWord k M h d):=by
  simpa only [profileWord,List.length_ofFn] using reads_matrix (reads_profile all_)

theorem parent_trace {s:ℕ→Bool} {b M:ℕ} {k h r:ℤ} (mp:0 < M) (shift:h≡r*k [ZMOD (M:ℤ)])
    (all_:∀t≤M,subcounts (zeroPrefix s) b t=profile k M h t):
    trace (digitsMatrix s b M)=trace (matrixWord (word k M)):=by
  rw [actual_profile_matrix all_,profile_full_trace mp shift]

theorem mixed_trace {s:ℕ→Bool} {b d e M:ℕ} {k h v r:ℤ} (mp:0 < M) (len:d+e=M)
    (shift:h≡r*k [ZMOD (M:ℤ)]) (match_:v≡h+(d:ℤ)*k [ZMOD (M:ℤ)])
    (left:∀t≤d,subcounts (zeroPrefix s) b t=profile k M h t)
    (right:∀t≤e,subcounts (zeroPrefix s) (b+d) t=profile k M v t):
    trace (digitsMatrix s b M)=trace (matrixWord (word k M)):=by
  have mat:=digits_join s b d e
  rw [len,actual_profile_matrix left,actual_profile_matrix right,←append_matrix,←profile_join mp match_,len] at mat
  rw [mat,profile_full_trace mp shift]

#print axioms actual_profile_matrix
#print axioms parent_trace
#print axioms mixed_trace
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

