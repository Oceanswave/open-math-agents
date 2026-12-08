import NormalPrefixRange
import ExtremalExponent
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Bisection CenterGrowth Set OMA.S_oeis_a048820

private theorem project_of_interior {n h i j:ℕ} (hn:h ≤ n) {y:ℝ} (hit:y∈Bisection.cell n i)
    (inside:y∈Ioo ((j:ℝ)/2^h) (((j:ℝ)+1)/2^h)):i/2^(n-h)=j:=by
  let t:ℕ:=2^(n-h)
  have fac:(2:ℝ)^n=t*2^h:=by dsimp [t];push_cast;rw [←pow_add];congr 1;omega
  obtain ⟨lo,hi⟩:=mem_cell.mp hit
  rw [fac,mul_assoc] at lo hi
  have H:0 < (2:ℝ)^h:=by positivity
  have tp:0 < (t:ℝ):=by dsimp [t];positivity
  have l: (j:ℝ) < 2^h*y:=by simpa only [mul_comm y] using (div_lt_iff₀ H).mp inside.1
  have r: (2:ℝ)^h*y < (j:ℝ)+1:=by simpa only [mul_comm y] using (lt_div_iff₀ H).mp inside.2
  have a:(t:ℝ)*j < (i:ℝ)+1:=(mul_lt_mul_of_pos_left l tp).trans_le hi
  have b:(i:ℝ) < (t:ℝ)*((j:ℝ)+1):=lo.trans_lt (mul_lt_mul_of_pos_left r tp)
  have low:t*j ≤ i:=Nat.le_of_lt_succ (by exact_mod_cast a)
  have high:i < t*(j+1):=by exact_mod_cast b
  exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using low) (by simpa [Nat.mul_comm] using high)

theorem decision_of_uniqueness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (unique:∀ l∈Ioo (5/12:ℝ) (3/7),∀ u∈Ioo (5/12:ℝ) (3/7),f l=l → f u=u →
      ExponentAtMostTwo l → ExponentAtMostTwo u → l=u):UniformCellDecision:=by
  obtain ⟨l,u,wl,wu,fl,fu,tl,tu,enclose⟩:=extremal_exponents hf
  have same:=unique l wl u wu fl fu tl tu
  have half:l∈Ioo (0:ℝ) (1/2):=⟨by linarith [wl.1],by linarith [wl.2]⟩
  intro h
  let j:=address l h
  let D:=Ioo ((j:ℝ)/2^h) (((j:ℝ)+1)/2^h)
  let seed:=Bisection.cell 16 27549
  let K:=seed∩Dᶜ
  have own:l∈D:=by
    have S:0 < (2:ℝ)^h:=by positivity
    obtain ⟨a,b⟩:=cell_address half.1.le h
    have nd:=Orbit.no_left_dyadic hf half fl h j
    refine ⟨lt_of_le_of_ne ((div_le_iff₀ S).mpr (by simpa only [mul_comm l] using a)) (Ne.symm nd),?_⟩
    exact (lt_div_iff₀ S).mpr (by simpa only [mul_comm l] using b)
  have compact:IsCompact K:=isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have dom:K⊆Icc (0:ℝ) 1:=by
    intro z hz
    have w:=MinkowskiSeparation.Bisection.seed_open hz.1
    exact ⟨by linarith [w.1],by linarith [w.2]⟩
  have none:∀ z∈K,f z≠z:=by
    rintro z hz fixed
    have w:=MinkowskiSeparation.Bisection.seed_open hz.1
    obtain ⟨lo,hi⟩:=enclose z ⟨w.1.le,w.2.le⟩ fixed
    have eq:z=l:=le_antisymm (hi.trans_eq same.symm) lo
    exact hz.2 (eq ▸ own)
  obtain ⟨N,prune⟩:=compact_pruning hf compact dom none
  let n:=max (max h N) 16
  have hn:h ≤ n:=(le_max_left ..).trans (le_max_left ..)
  have nn:N ≤ n:=(le_max_right ..).trans (le_max_left ..)
  have late:16 ≤ n:=le_max_right .. 
  refine ⟨n,hn,?_⟩
  have only (i:ℕ) (c:normalCell n i):i/2^(n-h)=j:=by
    have live:=normal_live_after_seed c late
    have overlap:overlaps n i 16 27549:=by
      obtain ⟨a,b⟩:=live.1
      change 27549*2^n ≤ 65536*(i+1) at a
      change 65536*i ≤ 27550*2^n at b
      constructor
      · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm i 65536,show (27549:ℕ)+1=27550 by decide] using b
      · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm (i+1) 65536] using a
    obtain ⟨y,yc,ys⟩:=(overlap_iff ..).mp overlap
    by_contra ne
    have out:y∉D:=fun in_=>ne (project_of_interior hn yc in_)
    exact prune n nn i c.1 ⟨y,⟨ys,out⟩,yc⟩ live
  intro i k ci ck
  exact (only i ci).trans (only k ck).symm

theorem decision_iff_unique {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    UniformCellDecision ↔ ∀ l∈Ioo (5/12:ℝ) (3/7),∀ u∈Ioo (5/12:ℝ) (3/7),f l=l → f u=u →
      ExponentAtMostTwo l → ExponentAtMostTwo u → l=u:=
  ⟨fun d _ l _ u fl fu tl tu=>unique_of_cell_decision hf d l u fl fu tl tu,decision_of_uniqueness hf⟩

#print axioms decision_iff_unique
end MinkowskiSeparation.MixedGrowth

