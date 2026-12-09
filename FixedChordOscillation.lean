import ChordPathSeparation
import GraphSupportUniqueness
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.ChordOscillation
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks Bisection MixedGrowth MixedGrowth.Chords CenterGrowth OMA.S_oeis_a048820 Set

noncomputable def rayBox (x:ℝ) (n:ℕ):Box:=mesh n (address x n)
theorem ray_step {x:ℝ} (xp:0≤x) (n:ℕ):rayBox x (n+1)=(rayBox x n).left ∨ rayBox x (n+1)=(rayBox x n).right:=by
  unfold rayBox
  rw [address_succ xp]
  cases h:bit x n <;> simp [mesh_left,mesh_right]
theorem flat_row {x:ℝ} (xp:0≤x) {N:ℕ} (cap:∀m≥N,areaPair m (indexAt x m)<2^m) (base:ℕ) (late:N≤base):
    ∃k≤34,100*areaPair (base+k) (indexAt x (base+k))≤27*2^(base+k):=by
  obtain ⟨k,K,H|H⟩:=escapes_in_34 (rayBox x) (ray_step xp) 1 base
  · refine ⟨k,K,?_⟩
    rw [one_mul] at H
    change 100*((vertex (base+k) (address x (base+k))).2*(vertex (base+k) (address x (base+k)+1)).2)≤27*2^(base+k)
    rw [←Nat.mul_assoc]
    exact_mod_cast H
  · change (1:ℝ)*(↑(2^(base+k):ℕ))<((vertex (base+k) (address x (base+k))).2:ℝ)*(vertex (base+k) (address x (base+k)+1)).2 at H
    rw [one_mul] at H
    have V:2^(base+k)<areaPair (base+k) (indexAt x (base+k)):=by
      change _<(vertex (base+k) (address x (base+k))).2*(vertex (base+k) (address x (base+k)+1)).2
      exact_mod_cast H
    exact ((not_lt_of_ge V.le) (cap _ (by omega))).elim

theorem flat_secant_at_row {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (half:x∈Ioo (0:ℝ) (1/2))
    (fx:f x=x) {n:ℕ} (cap:100*areaPair n (indexAt x n)≤27*2^n):
    ∃t∈Icc (0:ℝ) 1,t≠x ∧ |t-x|≤1/((n:ℝ)+1) ∧ 100*|f t-x|≤27*|t-x|:=by
  let i:=address x n
  have unit_:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have Yu:f x∈Ico (0:ℝ) 1:=fx.symm ▸ ⟨half.1.le,by linarith [half.2]⟩
  have nd:Nondyadic (f x):=fx.symm ▸ Orbit.no_left_dyadic hf half fx
  obtain ⟨fit,L,R⟩:=graph_interior hf unit_ Yu nd n
  rw [fx] at fit L R
  let a:=point n i
  let b:=point n (i+1)
  have A:a<x:=L
  have B:x<b:=R
  obtain ⟨au,fa⟩:=mesh_value hf fit.le
  obtain ⟨bu,fb⟩:=mesh_value hf (show i+1≤2^n by omega)
  have fa':f a≤x:=fx ▸ Orbit.increasing hf au unit_ A.le
  have fb':x≤f b:=fx ▸ Orbit.increasing hf unit_ bu B.le
  let P:ℝ:=((vertex n i).2:ℝ)*(vertex n (i+1)).2
  have pp:0<P:=mul_pos (by exact_mod_cast positive n i) (by exact_mod_cast positive n (i+1))
  have dy:f b-f a=1/(2:ℝ)^n:=by dsimp only [a,b];rw [fa,fb];push_cast;ring
  have spatial:b-a=1/P:=width n i fit
  have budget:100*P≤27*(2:ℝ)^n:=by
    unfold P
    change 100*((vertex n i).2*(vertex n (i+1)).2)≤27*2^n at cap
    have C:=cap
    exact_mod_cast C
  have slope:100*(f b-f a)≤27*(b-a):=by
    rw [dy,spatial,mul_one_div,mul_one_div]
    exact (div_le_div_iff₀ (by positivity) pp).mpr budget
  have w:b-a≤1/((n:ℝ)+1):=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i fit
  by_cases G:100*(x-f a)≤27*(x-a)
  · refine ⟨a,au,A.ne,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr A.le)];linarith only [w,B]
    · rw [abs_of_nonpos (sub_nonpos.mpr fa'),abs_of_nonpos (sub_nonpos.mpr A.le)];linarith only [G]
  · refine ⟨b,bu,B.ne',?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr B.le)];linarith only [w,A]
    · rw [abs_of_nonneg (sub_nonneg.mpr fb'),abs_of_nonneg (sub_nonneg.mpr B.le)];linarith only [lt_of_not_ge G,slope]

theorem reversing_flat_and_bounded {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∀δ:ℝ,0<δ → ∃t∈Icc (0:ℝ) 1,t≠x ∧ |t-x|<δ ∧
      100*|f t-x|≤27*|t-x|) ∧ ∀ε:ℝ,0<ε → ∃δ:ℝ,0<δ ∧
      ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(199/100+ε)*|t-x|:=by
  obtain ⟨x,S,F,⟨N,A⟩,cap⟩:=reverse_calibrated_with_area hf rev
  have H:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [S.1],by linarith [S.2]⟩
  refine ⟨x,S,F,?_,cap⟩
  intro δ dp
  obtain ⟨m,near_⟩:=exists_nat_one_div_lt dp
  obtain ⟨k,_,low⟩:=flat_row H.1.le A (N+m) (by omega)
  obtain ⟨t,U,ne,d,g⟩:=flat_secant_at_row hf H F low
  have dist:1/(((N+m+k:ℕ):ℝ)+1)≤1/((m:ℝ)+1):=one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show m+1≤N+m+k+1 by omega))
  exact ⟨t,U,ne,(d.trans dist).trans_lt near_,g⟩
#print axioms flat_row
#print axioms flat_secant_at_row
#print axioms reversing_flat_and_bounded
end MinkowskiSeparation.ChordOscillation
