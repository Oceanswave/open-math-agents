import ContactZeroSpacing
open private MinkowskiSeparation.MixedGrowth.near_edge from DyadicMixing
namespace MinkowskiSeparation.MixedGrowth.Chords

theorem nondyadic_recurrent {x:ℝ} (xp:0≤x) (nd:Nondyadic x):recurrentDigits (bit x):=by
  intro a v
  by_contra! no
  let side:= !v
  have same (j:ℕ):bit x (a+j)=side:=by have h:=no (a+j) (by omega);cases v <;> cases e:bit x (a+j) <;> simp_all [side]
  let i:=sideIndex (address x a) side
  let gap:=|x-(i:ℝ)/2^a|
  have gp:0 < gap:=abs_pos.mpr (sub_ne_zero.mpr (nd a i))
  obtain ⟨t,grow⟩:=pow_unbounded_of_one_lt (1/gap) (by norm_num : (1:ℝ) < 2)
  have word:=constant_word xp side a t (fun j _=>same j)
  change sideIndex (address x (a+t)) side=2^t*i at word
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (a+t) side
  rw [word,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) a t] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel] at near
  have upper:gap≤1/(2:ℝ)^t:=near.trans (one_div_le_one_div_of_le (by positivity)
    (by have h:1≤(2:ℝ)^a:=one_le_pow₀ (by norm_num);nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤(2:ℝ)^t by positivity)]))
  exact (not_lt_of_ge ((le_div_iff₀ (show (0:ℝ) < 2^t by positivity)).mp upper))
    (by simpa only [mul_comm] using (div_lt_iff₀ gp).mp grow)

theorem recurrence_flip {s:ℕ→Bool} (rec_:recurrentDigits s):recurrentDigits (fun n=> !s n):=by
  intro n v;obtain ⟨j,jn,val⟩:=rec_ n (!v);exact ⟨j,jn,by simp [val]⟩

theorem spacing_mix {s:ℕ→Bool} (space_:zeroSpacing s 4 6) (rec_:recurrentDigits s):
    ∃ B:ℕ,∀ m:ℕ,Mixed s m (m+B):=by
  obtain ⟨T,gaps⟩:=space_
  obtain ⟨Z,zt,first⟩:=rec_ T false
  have covered (j:ℕ) (late:Z≤j):∃ i:ℕ,Z≤ i ∧ i≤j ∧ s i=false ∧ j < i+6:=by
    induction j,late using Nat.le_induction with
    | base=>exact ⟨Z,le_rfl,le_rfl,first,by omega⟩
    | succ j late ih=>
      obtain ⟨i,zi,ij,iz,near⟩:=ih
      obtain ⟨d,dl,du,last,_⟩:=gaps i (by omega) iz
      by_cases past:i+d≤j+1
      · exact ⟨i+d,by omega,past,last,by omega⟩
      · exact ⟨i,zi,by omega,iz,by omega⟩
  have witness (a:ℕ) (large:Z≤a):Mixed s a (a+8):=by
    obtain ⟨i,zi,ia,iz,close⟩:=covered (a+5) (by omega)
    obtain ⟨d,dl,du,_,next⟩:=gaps i (by omega) iz
    intro v;cases v
    · exact ⟨i,by omega,by omega,iz⟩
    · exact ⟨i+1,by omega,by omega,next 1 (by decide) (by omega)⟩
  refine ⟨Z+8,?_⟩
  intro a v
  obtain ⟨j,low,hi,bit_⟩:=witness (max a Z) (le_max_right ..) v
  exact ⟨j,(le_max_left ..).trans low,by omega,bit_⟩

#print axioms nondyadic_recurrent
#print axioms spacing_mix
end MinkowskiSeparation.MixedGrowth.Chords

