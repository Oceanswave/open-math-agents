import RationalRayChains
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem signed_hull {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {h j k:ℕ}
    (jk:j≤k) (fit:k≤2^h):
    let A:=point h j;let B:=point h k;let a:ℝ:=(j:ℝ)/2^h;let b:ℝ:=(k:ℝ)/2^h
    (b<A → ∀x∈Icc a B,f x<x) ∧ (B<a → ∀x∈Icc A b,x<f x):=by
  let A:=point h j;let B:=point h k;let a:ℝ:=(j:ℝ)/2^h;let b:ℝ:=(k:ℝ)/2^h
  obtain ⟨AA,av⟩:=mesh_value hf (jk.trans fit)
  obtain ⟨BB,bv⟩:=mesh_value hf fit
  have lb:0≤a:=by dsimp [a];positivity
  have ub:b≤1:=(div_le_one (by positivity)).mpr (by exact_mod_cast fit)
  have inc:=mono_strict hf
  dsimp only
  constructor
  · intro sep x mem
    have X:x∈Icc (0:ℝ) 1:=⟨lb.trans mem.1,mem.2.trans BB.2⟩
    by_cases left:x<A
    · exact ((inc.lt_iff_lt X AA).mpr left).trans_le (av ▸ mem.1)
    · exact ((inc.le_iff_le X BB).mpr mem.2).trans_lt (bv.symm ▸ sep.trans_le (le_of_not_gt left))
  · intro sep x mem
    have X:x∈Icc (0:ℝ) 1:=⟨AA.1.trans mem.1,mem.2.trans ub⟩
    by_cases right:B<x
    · exact mem.2.trans_lt (bv ▸ (inc.lt_iff_lt BB X).mpr right)
    · exact ((le_of_not_gt right).trans_lt sep).trans_le (av ▸ (inc.le_iff_le AA X).mpr mem.1)

def hullTest (h j k:ℕ) (l u:ℚ):Bool:=
  let M:ℚ:=2^h;let a:ℚ:=j/M;let b:ℚ:=k/M
  let A:=pointQ h j;let B:=pointQ h k
  decide (j≤k ∧ k≤2^h ∧ ((b<A ∧ a≤l ∧ u≤B) ∨ (B<a ∧ A≤l ∧ u≤b)))

theorem hull_sound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {h j k:ℕ} {l u:ℚ}
    (accept:hullTest h j k l u=true):
    (∀x∈Icc (l:ℝ) u,f x<x) ∨ (∀x∈Icc (l:ℝ) u,x<f x):=by
  unfold hullTest at accept
  obtain ⟨jk,fit,cover⟩:=of_decide_eq_true accept
  obtain ⟨down,up⟩:=signed_hull hf jk fit
  have point_cast (v:ℕ):((pointQ h v:ℚ):ℝ)=point h v:=by simp [pointQ,point]
  rcases cover with ⟨g,a,b⟩|⟨g,a,b⟩
  · left
    have G:((k:ℝ)/2^h)<point h j:=by simpa [←point_cast] using Rat.cast_lt (K:=ℝ) |>.mpr g
    intro x mem
    apply down G x
    exact ⟨(by simpa using Rat.cast_le (K:=ℝ) |>.mpr a : (j:ℝ)/2^h≤(l:ℝ)).trans mem.1,
      mem.2.trans (by simpa [←point_cast] using Rat.cast_le (K:=ℝ) |>.mpr b)⟩
  · right
    have G:point h k<((j:ℝ)/2^h):=by simpa [←point_cast] using Rat.cast_lt (K:=ℝ) |>.mpr g
    intro x mem
    apply up G x
    exact ⟨(by simpa [←point_cast] using Rat.cast_le (K:=ℝ) |>.mpr a : point h j≤(l:ℝ)).trans mem.1,
      mem.2.trans (by simpa using Rat.cast_le (K:=ℝ) |>.mpr b)⟩
#print axioms signed_hull
#print axioms hull_sound
end MinkowskiSeparation.LevelTest

