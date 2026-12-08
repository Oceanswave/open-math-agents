import UniqueLiveJump
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Jump

theorem dyadic_near_track {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N h : ℕ}
    (fit : J ≤ 2^N) (early : h ≤ N) (gap : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    ∃ i : ℕ,i < 2^h ∧ Track (mesh h i) ((J:ℝ)/2^N) := by
  let y:ℝ:=(J:ℝ)/2^N
  let S:ℕ:=2^(N-h)
  have scale : 2^h*S=2^N:=by dsimp[S];rw [←pow_add,Nat.add_sub_of_le early]
  have sr:((2:ℝ)^h)*(S:ℝ)=2^N:=by exact_mod_cast scale
  have pos:0 < (2:ℝ)^N:=by positivity
  have exp:(2:ℝ)^N*y=J:=by dsimp[y];field_simp
  have unit:y∈Icc (0:ℝ) 1:=⟨by dsimp[y];positivity,(div_le_one pos).mpr (by exact_mod_cast fit)⟩
  obtain ⟨i,hi,l,r,ly,ry⟩:=locate hf unit h
  have close:|(2:ℝ)^N*f y-J|<1:=by
    rw [←exp,←mul_sub,abs_mul,abs_of_pos pos]
    have h:=(lt_div_iff₀ pos).mp gap
    change |f y-y| * 2^N < 1 at h
    linarith only [h]
  obtain ⟨ll,rr⟩:=abs_lt.mp close
  have sp:0 < (S:ℝ):=by dsimp[S];positivity
  have left:((i:ℝ)*S) < J+1:=by
    have a:=mul_le_mul_of_nonneg_right ly sp.le
    linarith only [a,rr,congrArg (fun t:ℝ=>t*f y) sr]
  have right:(J:ℝ) < ((i:ℝ)+1)*S+1:=by
    have a:=mul_le_mul_of_nonneg_right ry sp.le
    linarith only [a,ll,congrArg (fun t:ℝ=>t*f y) sr]
  have ln : i*S ≤ J:=by exact Nat.le_of_lt_succ (by exact_mod_cast left)
  have rn : J ≤ (i+1)*S:=by exact Nat.le_of_lt_succ (by exact_mod_cast right)
  have ly' : (i:ℝ) ≤ (2:ℝ)^h*y:=by
    apply (mul_le_mul_iff_left₀ sp).mp
    have h:(i:ℝ)*S ≤ J:=by exact_mod_cast ln
    linarith only [h,exp,congrArg (fun t:ℝ=>t*y) sr]
  have ry' : (2:ℝ)^h*y ≤ (i:ℝ)+1:=by
    apply (mul_le_mul_iff_left₀ sp).mp
    have h:(J:ℝ) ≤ ((i:ℝ)+1)*S:=by exact_mod_cast rn
    linarith only [h,exp,congrArg (fun t:ℝ=>t*y) sr]
  have b:0 < ((vertex h i).2:ℝ):=by exact_mod_cast positive h i
  have d:0 < ((vertex h (i+1)).2:ℝ):=by exact_mod_cast positive h (i+1)
  exact ⟨i,hi,(div_le_iff₀ b).mp l,(le_div_iff₀ d).mp r,by change (i:ℝ) ≤ ((2^h:ℕ):ℝ)*y;simpa using ly',by change ((2^h:ℕ):ℝ)*y ≤ (i:ℝ)+1;simpa using ry'⟩

theorem touch_at_window {s : Box} {y : ℝ} (track : Track s y) (win : (27549:ℝ) ≤ 65536*y ∧ 65536*y ≤ 27550) : Touch s := by
  obtain ⟨_,_,l,r⟩:=track
  have lo:=mul_le_mul_of_nonneg_left win.1 (Nat.cast_nonneg (α:=ℝ) s.m)
  have hi:=mul_le_mul_of_nonneg_left win.2 (Nat.cast_nonneg (α:=ℝ) s.m)
  constructor
  · exact_mod_cast (by nlinarith only [lo,r] : (27549:ℝ)*s.m ≤ 65536*((s.j:ℝ)+1))
  · exact_mod_cast (by nlinarith only [hi,l] : (65536:ℝ)*s.j ≤ 27550*s.m)

theorem nested_step_exclusion {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s : Box} (lock_ : Locked s)
    {h H I : ℕ} (hm : s.m=2^h) (L : I*s.b < (2^H)*s.a) (R : (2^H)*s.c < (I+1)*s.d)
    {N J : ℕ} (low : h ≤ N) (high : N ≤ H) (fit : J ≤ 2^N)
    (win : (27549:ℝ) ≤ 65536*((J:ℝ)/2^N) ∧ 65536*((J:ℝ)/2^N) ≤ 27550) :
    1/(2:ℝ)^N ≤ |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| := by
  by_contra! close
  let y:ℝ:=(J:ℝ)/2^N
  obtain ⟨i,ok,track⟩:=dyadic_near_track hf fit low close
  obtain ⟨eq,unique⟩:=locked_depth lock_ hm
  have ind:=unique i ok (live_of_track ⟨track,touch_at_window track win⟩)
  rw [ind,←eq] at track
  have bp:0 < (s.b:ℝ):=by rw [eq];exact_mod_cast positive h s.j
  have dp:0 < (s.d:ℝ):=by rw [eq];exact_mod_cast positive h (s.j+1)
  have LL:(I:ℝ)*s.b < (2:ℝ)^H*s.a:=by exact_mod_cast L
  have RR:(2:ℝ)^H*s.c < ((I:ℝ)+1)*s.d:=by exact_mod_cast R
  have mp:0 ≤ (2:ℝ)^H:=by positivity
  have a:(I:ℝ) < (2:ℝ)^H*y:=(mul_lt_mul_iff_left₀ bp).mp (by
    nlinarith only [LL,mul_le_mul_of_nonneg_left track.1 mp])
  have b:(2:ℝ)^H*y < (I:ℝ)+1:=(mul_lt_mul_iff_left₀ dp).mp (by
    nlinarith only [RR,mul_le_mul_of_nonneg_left track.2.1 mp])
  have hr:H=N+(H-N):=by omega
  have e:(2:ℝ)^H*y=((2^(H-N)*J:ℕ):ℝ):=by
    dsimp[y];nth_rw 1 [hr];rw [pow_add];push_cast;field_simp
  rw [e] at a b
  have A:I < 2^(H-N)*J:=by exact_mod_cast a
  have B:2^(H-N)*J < I+1:=by exact_mod_cast b
  omega

#print axioms dyadic_near_track
#print axioms nested_step_exclusion
end MinkowskiSeparation.CenterGrowth

