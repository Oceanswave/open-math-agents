import LocalizedOverlapFrontier
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem midpoint_overlap {n i:ℕ} (c:splitCandidate n i):((middleQ (mesh n i):ℚ):ℝ)∈fineOverlap n i:=by
  let s:=mesh n i
  have b:0<(s.b:ℝ):=by exact_mod_cast positive n i
  have d:0<(s.d:ℝ):=by exact_mod_cast positive n (i+1)
  have M:0<(s.m:ℝ):=by change 0<((2^n:ℕ):ℝ);positivity
  have M':0<2*(s.m:ℝ):=by positivity
  have left:2*(s.m:ℝ)*s.a<(2*(s.j:ℝ)+1)*s.b:=by exact_mod_cast c.2.2.2.1
  have right:(2*(s.j:ℝ)+1)*s.d<2*(s.m:ℝ)*s.c:=by exact_mod_cast c.2.2.2.2.1
  have e:((middleQ s:ℚ):ℝ)=(2*(s.j:ℝ)+1)/(2*(s.m:ℝ)):=by simp [middleQ]
  rw [e]
  have dy:(s.m:ℝ)=(2:ℝ)^n:=by simp [s,mesh]
  unfold fineOverlap meshInterval
  rw [←dy]
  change ((s.j:ℝ)/s.m≤_ ∧ _≤((s.j:ℝ)+1)/s.m) ∧ ((s.a:ℝ)/s.b≤_ ∧ _≤(s.c:ℝ)/s.d)
  refine ⟨⟨(div_le_div_iff₀ M M').mpr (by nlinarith),(div_le_div_iff₀ M' M).mpr (by nlinarith)⟩,
    (div_le_div_iff₀ b M').mpr (by linarith only [left]),(div_le_div_iff₀ M' d).mpr (by linarith only [right])⟩

theorem candidate_halves {n i:ℕ} (c:splitCandidate n i):
    let s:=mesh n i;let z:ℝ:=middleQ s
    Icc ((lowerQ s:ℚ):ℝ) z⊆fineOverlap n i ∧ Icc z ((upperQ s:ℚ):ℝ)⊆fineOverlap n i:=by
  dsimp only
  let z:ℝ:=middleQ (mesh n i)
  have hit:=midpoint_overlap c
  have lo:((lowerQ (mesh n i):ℚ):ℝ)=max (5/12) (max ((i:ℝ)/2^n) (point n i)):=by simp [lowerQ,mesh,point]
  have hi:((upperQ (mesh n i):ℚ):ℝ)=min (3/7) (min (((i:ℝ)+1)/2^n) (point n (i+1))):=by simp [upperQ,mesh,point]
  rw [lo,hi]
  constructor
  · rintro t ⟨l,r⟩
    exact ⟨⟨((le_max_left ..).trans (le_max_right ..)).trans l,r.trans hit.1.2⟩,
      ((le_max_right ..).trans (le_max_right ..)).trans l,r.trans hit.2.2⟩
  · rintro t ⟨l,r⟩
    exact ⟨⟨hit.1.1.trans l,r.trans ((min_le_right ..).trans (min_le_left ..))⟩,
      hit.2.1.trans l,r.trans ((min_le_right ..).trans (min_le_right ..))⟩

def frontierSplit (s:Box) (k:ℕ):Bool:=
  !(frontier k s (lowerQ s) (middleQ s) && frontier k s (middleQ s) (upperQ s))

theorem frontier_split_exact {n i:ℕ} (c:splitCandidate n i) (k:ℕ):
    frontierSplit (mesh n i) k=fastSplit (mesh n i) (n+k):=by
  obtain ⟨L,R⟩:=candidate_halves c
  have H:=failed_split_iff c.1 (n+k)
  dsimp only at H
  rw [←localized_frontier c.1 k L,←localized_frontier c.1 k R] at H
  simp only [frontierSplit]
  grind

theorem five_iff_local_frontier:(type_of% @OMA.S_oeis_a048820.main) ↔ ∀n i:ℕ,splitCandidate n i →
    ∃d:ℕ,frontierSplit (mesh n i) (d+1)=true:=by
  rw [split_relative_criterion]
  exact forall_congr' (fun n=>forall_congr' (fun i=>forall_congr' (fun c=>exists_congr (fun d=>by rw [frontier_split_exact c]))))
#print axioms midpoint_overlap
#print axioms candidate_halves
#print axioms frontier_split_exact
#print axioms five_iff_local_frontier
end MinkowskiSeparation.LevelTest

