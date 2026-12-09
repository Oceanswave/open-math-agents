import TwoIterateMeshHulls
import ExpandedSplitEscape
open private MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open from SplitTwoStepCensus
open private MinkowskiSeparation.LevelTest.unit_bounds from SplitChainCertificate
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def splitHull (n i h j k:ℕ):Bool:=
  let s:=mesh n i;let l:=lowerQ s;let z:=middleQ s;let u:=upperQ s
  decide (z<l ∨ u<z) || hullTest h j k l z || hullTest h j k z u

theorem recorded_hulls:
    splitHull 5 13 9 217 220=true ∧ splitHull 9 215 11 863 863=true ∧
    splitHull 10 430 12 1723 1723=true ∧ splitHull 14 6887 16 27551 27551=true ∧
    splitHull 16 27549 18 110197 110197=true:=by decide +kernel

theorem early_hull {n i:ℕ} (cand:splitCandidate n i) (early:n+1≤22865466):
    ∃h j k:ℕ,h≤18 ∧ splitHull n i h j k=true:=by
  let s:=mesh n i;let l:=lowerQ s;let z:=middleQ s;let u:=upperQ s
  by_cases off:z<l ∨ u<z
  · exact ⟨0,0,0,by decide,by simp [splitHull,s,l,z,u] at off ⊢;tauto⟩
  push Not at off
  have zb:z∈Icc (5/12:ℚ) (3/7):=⟨(le_max_left ..).trans off.1,off.2.trans (min_le_left ..)⟩
  have Z:(z:ℝ)=((2*i+1:ℕ):ℝ)/2^(n+1):=by simp [z,middleQ,s,mesh,pow_succ,mul_comm]
  have dom:((2*i+1:ℕ):ℝ)/2^(n+1)∈Icc (5/12:ℝ) (3/7):=by rw [←Z];exact ⟨by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr zb.1,by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr zb.2⟩
  let hf:=MinkowskiConstruction.exists_question
  have seen:=(CenterGrowth.expanded_step_census hf (j:=2*i+1) (by omega) early (MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open dom)).1.mp (LocalSplit.candidate_small_step cand hf)
  simp only [CenterGrowth.fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at seen
  obtain ⟨A,B,C,D,E⟩:=recorded_hulls
  rcases seen with hit|hit|hit|hit|hit
  all_goals obtain ⟨p,q⟩:=hit
  · obtain ⟨rfl,rfl⟩:n=5 ∧ i=13:=by omega
    exact ⟨9,217,220,by decide,A⟩
  · obtain ⟨rfl,rfl⟩:n=9 ∧ i=215:=by omega
    exact ⟨11,863,863,by decide,B⟩
  · obtain ⟨rfl,rfl⟩:n=10 ∧ i=430:=by omega
    exact ⟨12,1723,1723,by decide,C⟩
  · obtain ⟨rfl,rfl⟩:n=14 ∧ i=6887:=by omega
    exact ⟨16,27551,27551,by decide,D⟩
  · obtain ⟨rfl,rfl⟩:n=16 ∧ i=27549:=by omega
    exact ⟨18,110197,110197,by decide,E⟩

theorem hull_split_clears {n i h j k:ℕ} (fit:i<2^n) (ok:splitHull n i h j k=true):
    ∃d:ℕ,fastSplit (mesh n i) (n+(d+1))=true:=by
  let s:=mesh n i;let l:=lowerQ s;let z:=middleQ s;let u:=upperQ s
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨A,B⟩:=MinkowskiSeparation.LevelTest.unit_bounds fit hf
  have Z:=midpoint_unit fit
  have cl {x y:ℚ} (X:x∈Icc (0:ℚ) 1) (Y:y∈Icc (0:ℚ) 1) (g:hullTest h j k x y=true):∃r:ℕ,overlapsAt r x y=false:=by
    apply (segment_clear_iff hf X Y).mp
    intro t T
    rcases hull_sound hf g with down|up
    · exact (down t T).ne
    · exact (up t T).ne'
  change (decide (z<l ∨ u<z) || hullTest h j k l z || hullTest h j k z u)=true at ok
  have one:(∃r,overlapsAt r l z=false) ∨ ∃r,overlapsAt r z u=false:=by
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with ((L|R)|win)|win
    · left;apply (segment_clear_iff hf A Z).mp;intro t T;exact ((by exact_mod_cast L : (z:ℝ)<l).not_ge (T.1.trans T.2)).elim
    · right;apply (segment_clear_iff hf Z B).mp;intro t T;exact ((by exact_mod_cast R : (u:ℝ)<z).not_ge (T.1.trans T.2)).elim
    · exact Or.inl (cl A Z win)
    · exact Or.inr (cl Z B win)
  rcases one with ⟨r,H⟩|⟨r,H⟩
  all_goals
    have eq:=failed_split_iff fit r
    change fastSplit s r=false ↔ overlapsAt r l z=true ∧ overlapsAt r z u=true at eq
    have hit:fastSplit s r=true:=by grind
    exact ⟨r,by simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fast_persists fit r (n+1) hit⟩
#print axioms recorded_hulls
#print axioms early_hull
#print axioms hull_split_clears
end MinkowskiSeparation.LevelTest
