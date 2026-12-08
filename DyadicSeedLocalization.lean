import DyadicStepLocalization
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def seedHits (s : Box) : Prop := 5*s.m ≤ 12*(s.j+1) ∧ 7*s.j ≤ 3*s.m ∧
    s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m
instance (s : Box) : Decidable (seedHits s):=by unfold seedHits;infer_instance

theorem seed_hits_of_track {s : Box} {x : ℝ} (track : Track s x) (win : x∈Ioo (5/12:ℝ) (3/7)) : seedHits s := by
  obtain ⟨a,c,l,r⟩:=track
  have low:(5:ℝ) ≤ 12*x:=by linarith only [win.1]
  have high:(7:ℝ)*x ≤ 3:=by linarith only [win.2]
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by nlinarith only [r,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) s.m)] :
      (5:ℝ)*s.m ≤ 12*((s.j:ℝ)+1))
  · exact_mod_cast (by nlinarith only [l,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) s.m)] :
      (7:ℝ)*s.j ≤ 3*s.m)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) s.m),
      mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) s.b)] : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) s.m),
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) s.d)] : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_at_twelve : (Finset.Icc 1705 1756).filter (fun i=>seedHits (mesh 12 i))={1721} := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_at_sixteen : (Finset.Icc 27535 27552).filter (fun i=>seedHits (mesh 16 i))={27549} := by decide +kernel

theorem seed_for_small_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N : ℕ}
    (deep : 16 ≤ N) (win : (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7))
    (near : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    27549 ≤ 65536*((J:ℝ)/2^N) ∧ 65536*((J:ℝ)/2^N) ≤ 27550 := by
  have fit:J ≤ 2^N:=by exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^N)).mp (win.2.trans_le (by norm_num)).le
  obtain ⟨j,_,small⟩:=dyadic_near_track hf fit (show 12 ≤ N by omega) near
  have good:=seed_hits_of_track small win
  have l:=good.1
  have r:=good.2.1
  change 5*4096 ≤ 12*(j+1) at l
  change 7*j ≤ 3*4096 at r
  have first:j∈(Finset.Icc 1705 1756).filter (fun j=>seedHits (mesh 12 j)):=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,good⟩
  rw [seed_at_twelve,Finset.mem_singleton] at first
  subst j
  let y:ℝ:=(J:ℝ)/2^N
  have A:(1721:ℝ) ≤ 4096*y:=small.2.2.1
  have B:(4096:ℝ)*y ≤ 1721+1:=small.2.2.2
  obtain ⟨i,_,track⟩:=dyadic_near_track hf fit deep near
  have hit:=seed_hits_of_track track win
  have C:(i:ℝ) ≤ 65536*y:=track.2.2.1
  have D:(65536:ℝ)*y ≤ (i:ℝ)+1:=track.2.2.2
  have low:27535 ≤ i:=by exact_mod_cast (by linarith only [A,D] : (27535:ℝ) ≤ i)
  have high:i ≤ 27552:=by exact_mod_cast (by linarith only [B,C] : (i:ℝ) ≤ 27552)
  have mem:i∈(Finset.Icc 27535 27552).filter (fun j=>seedHits (mesh 16 j)):=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low,high⟩,hit⟩
  rw [seed_at_sixteen,Finset.mem_singleton] at mem
  subst i
  change 27549 ≤ 65536*y ∧ 65536*y ≤ 27550
  exact ⟨C,by norm_num at D;exact D⟩

#print axioms seed_at_sixteen
#print axioms seed_for_small_step
end MinkowskiSeparation.CenterGrowth

