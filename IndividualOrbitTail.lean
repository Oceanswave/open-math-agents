import TrappedSeedHull
import DirectedRationalTails
import NontrivialFixedIrrational
open private MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem drift_tail {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℚ}
    (within:∀ x∈Icc (a:ℝ) (b:ℝ),x∈Ioo (0:ℝ) 1) (free:∀ x∈Icc (a:ℝ) (b:ℝ),f x≠x)
    (Q:ℕ) (dir:Bool):rationalTail f Q dir a b:=by
  obtain ⟨S,cover_⟩:=isCompact_Icc.elim_finite_subcover (driftArc f) (open_drift f)
    (show Icc (a:ℝ) (b:ℝ) ⊆ ⋃ r:ℚ,driftArc f r from fun x w=>mem_iUnion.mpr
      (drift_covers_nonfixed hf (within x w) (free x w)))
  refine ⟨S.image Sum.inl,?_⟩
  intro x w
  have wx:(x:ℝ)∈Icc (a:ℝ) (b:ℝ):=⟨Rat.cast_le.mpr w.1,Rat.cast_le.mpr w.2⟩
  obtain ⟨r,hit⟩:=mem_iUnion.mp (cover_ wx)
  obtain ⟨hr,hit⟩:=mem_iUnion.mp hit
  exact ⟨.inl r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,hit⟩

theorem individual_tail {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ} (H:LowerExtrema f l u)
    {r y:ℚ} (hr:r∈Icc (0:ℚ) 1) (hy:y∈Icc (5/12:ℚ) (3/7))
    (eq:(y:ℝ)=f (r:ℝ)) (ne:r≠y):
    effectiveTail f r y ↔ (y:ℝ)<l ∨ u<(y:ℝ):=by
  have seed:(y:ℝ)∈Icc (5/12:ℝ) (3/7):=⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr hy.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr hy.2⟩
  have unit {v:ℝ} (h:v∈Icc (5/12:ℝ) (3/7)):v∈Icc (0:ℝ) 1:=⟨by linarith [h.1],by linarith [h.2]⟩
  have ru:(r:ℝ)∈Icc (0:ℝ) 1:=⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩
  have yu:=unit seed
  have lu:=unit ⟨H.lseed.1.le,H.lseed.2.le⟩
  have uu:=unit ⟨H.useed.1.le,H.useed.2.le⟩
  have ly:(y:ℝ)≠l:=fun h=>(Orbit.left_irrational hf ⟨by linarith [H.lseed.1],by linarith [H.lseed.2]⟩ H.leftFix) ⟨y,h⟩
  have uy:(y:ℝ)≠u:=fun h=>(Orbit.left_irrational hf ⟨by linarith [H.useed.1],by linarith [H.useed.2]⟩ H.rightFix) ⟨y,h⟩
  constructor
  · intro tail
    by_contra! inside
    have lr:l<(r:ℝ):=by
      by_contra! le
      have cmp:=Orbit.increasing hf ru lu le
      rw [←eq,H.leftFix] at cmp
      exact ly (le_antisymm cmp inside.1)
    have ur:(r:ℝ)<u:=by
      by_contra! le
      have cmp:=Orbit.increasing hf uu ru le
      rw [H.rightFix,←eq] at cmp
      exact uy (le_antisymm inside.2 cmp)
    exact fixed_pair_rejects_tail hf H.lseed.1.le H.useed.2.le H.leftFix H.rightFix ⟨lr,ur⟩ eq tail
  · intro out
    have pos:0 < |(y:ℝ)-r|:=abs_pos.mpr (sub_ne_zero.mpr (fun e=>ne (Rat.cast_inj.mp e.symm)))
    obtain ⟨Q,bound⟩:=exists_nat_one_div_lt pos
    have sqle:(Q:ℝ)+1≤((Q:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) Q,sq_nonneg (Q:ℝ)]
    refine ⟨Q,(one_div_le_one_div_of_le (by positivity) sqle).trans bound.le,?_⟩
    have E:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
    rcases out with lo|hi
    · have down (t:ℝ) (w:t∈Icc (5/12:ℝ) (y:ℝ)):f t<t:=by
        rcases w.1.eq_or_lt with h|h
        · rw [←h];exact E.1
        · exact H.leftSign t ⟨h,w.2.trans_lt lo⟩
      have sg:¬r<y:=by
        intro up
        have cmp:=Orbit.increasing hf ru yu (Rat.cast_le.mpr up.le)
        rw [←eq] at cmp
        exact (not_lt_of_ge cmp) (down _ ⟨seed.1,le_rfl⟩)
      rw [if_neg sg]
      apply drift_tail hf
      · push_cast;intro t w;exact ⟨by linarith [w.1],by linarith [w.2,seed.2]⟩
      · push_cast;intro t w;exact (down t w).ne
    · have up (t:ℝ) (w:t∈Icc (y:ℝ) (3/7:ℝ)):t<f t:=by
        rcases w.2.eq_or_lt with h|h
        · rw [h];exact E.2
        · exact H.rightSign t ⟨hi.trans_le w.1,h⟩
      have sg:r<y:=by
        by_contra! le
        have cmp:=Orbit.increasing hf yu ru (Rat.cast_le.mpr le)
        rw [←eq] at cmp
        exact (not_lt_of_ge cmp) (up _ ⟨le_rfl,seed.2⟩)
      rw [if_pos sg]
      apply drift_tail hf
      · push_cast;intro t w;exact ⟨by linarith [w.1,seed.1],by linarith [w.2]⟩
      · push_cast;intro t w;exact (up t w).ne'

theorem tail_iff_orbit_escape {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {r y:ℚ} (hr:r∈Icc (0:ℚ) 1) (hy:y∈Icc (5/12:ℚ) (3/7))
    (eq:(y:ℝ)=f (r:ℝ)) (ne:r≠y):
    effectiveTail f r y ↔ ∃ n:ℕ,(f^[n]) (y:ℝ)∉Icc (5/12:ℝ) (3/7):=by
  obtain ⟨l,u,H⟩:=lower_extrema_exist hf
  have seed:(y:ℝ)∈Icc (5/12:ℝ) (3/7):=⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr hy.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr hy.2⟩
  rw [individual_tail hf H hr hy eq ne,←not_forall]
  exact (show ((y:ℝ)<l ∨ u<(y:ℝ)) ↔ (y:ℝ)∉Icc l u by simp only [Set.mem_Icc]; constructor <;> intro h <;> rcases lt_or_ge (y:ℝ) l with q|q <;> grind).trans (trapped_iff_hull hf H seed).not.symm

#print axioms individual_tail
#print axioms tail_iff_orbit_escape
end MinkowskiSeparation.MixedGrowth.Chords

