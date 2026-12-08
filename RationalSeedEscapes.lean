import CanonicalEscapeCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem typed_seed_orbit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℚ}
    (hy:y∈Icc (5/12:ℚ) (3/7)) (n:ℕ):
    ((orbitRational y.num.toNat y.den n:ℚ):ℝ)=(f^[n+1]) (y:ℝ):=by
  have yp:0≤y:=le_trans (by norm_num) hy.1
  have castnum:((y.num.toNat:ℕ):ℝ)=(y.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr yp)
  have idy:(y:ℝ)=(y.num.toNat:ℝ)/y.den:=by rw [castnum,Rat.cast_def]
  have le:y.num.toNat≤y.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (div_le_one (by exact_mod_cast y.den_pos : (0:ℝ)<y.den)).mp
    rw [←idy]
    have yr:y≤1:=le_trans hy.2 (by norm_num)
    exact_mod_cast yr
  rw [idy]
  exact rational_iterate hf y.den_pos le n

theorem escape_all_rationals_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬twoLower f ↔ ∀ y∈Icc (5/12:ℚ) (3/7),∃ n:ℕ,orbitRational y.num.toNat y.den n∉Icc (5/12:ℚ) (3/7):=by
  have compare_ (y:ℚ) (hy:y∈Icc (5/12:ℚ) (3/7)) (n:ℕ):
      orbitRational y.num.toNat y.den n∈Icc (5/12:ℚ) (3/7) ↔ (f^[n+1]) (y:ℝ)∈Icc (5/12:ℝ) (3/7):=by
    rw [←typed_seed_orbit hf hy]
    have a:((5/12:ℚ):ℝ)=(5:ℝ)/12:=by norm_num
    have b:((3/7:ℚ):ℝ)=(3:ℝ)/7:=by norm_num
    simp only [Set.mem_Icc,←a,←b,Rat.cast_le]
  obtain ⟨l,u,H⟩:=lower_extrema_exist hf
  constructor
  · intro none y hy
    have seed:(y:ℝ)∈Icc (5/12:ℝ) (3/7):=⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr hy.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr hy.2⟩
    have le:=(H.bound l ⟨H.lseed.1.le,H.lseed.2.le⟩ H.leftFix).2
    have eu:l=u:=le_antisymm le (le_of_not_gt (fun h=>none ⟨l,H.lseed,u,H.useed,h,H.leftFix,H.rightFix⟩))
    by_contra! inside
    have stay:∀ n:ℕ,(f^[n]) (y:ℝ)∈Icc (5/12:ℝ) (3/7):=by
      intro n;cases n with
      | zero=>exact seed
      | succ n=>exact (compare_ y hy n).mp (inside n)
    have h:=(trapped_iff_hull hf H seed).mp stay
    have irr:=Orbit.left_irrational hf ⟨by linarith [H.lseed.1],by linarith [H.lseed.2]⟩ H.leftFix
    exact irr ⟨y,le_antisymm (eu ▸ h.2) h.1⟩
  · intro escapes
    apply (unique_iff_all_tails hf).mpr
    intro r y ru hy eq ne
    apply (tail_iff_orbit_escape hf ru hy eq ne).mpr
    obtain ⟨n,exit_⟩:=escapes y hy
    exact ⟨n+1,(compare_ y hy n).not.mp exit_⟩

#print axioms typed_seed_orbit
#print axioms escape_all_rationals_iff
end MinkowskiSeparation.MixedGrowth.Chords

