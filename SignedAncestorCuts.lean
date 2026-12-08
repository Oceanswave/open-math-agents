import AncestorLinearCuts
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def SymbolicAncestor.signedCut (v:SymbolicAncestor) (c a b s:ℚ):Inequality:=
  let l:=max 0 (v.lo a b)
  let u:=max 0 (v.hi a b)
  ⟨max (s*l^2) (s*u^2),max (s*v.j*l^2) (s*v.j*u^2),c+min (s*v.h*l) (s*v.h*u)⟩

theorem scaled_interval (s:ℝ) {l x u:ℝ} (L:l≤x) (U:x≤u):
    min (s*l) (s*u) ≤ s*x ∧ s*x ≤ max (s*l) (s*u):=by
  rcases le_total 0 s with p|p
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left L p),
      (mul_le_mul_of_nonneg_left U p).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left U p),
      (mul_le_mul_of_nonpos_left L p).trans (le_max_left ..)⟩

theorem signed_cut_valid {v:SymbolicAncestor} {c a b s:ℚ} {θ z M:ℝ}
    (low:(a:ℝ)≤θ) (high:θ≤b) (zp:0≤z) (mp:0≤M) (up:0<(v.eval θ).u)
    (hit:(c:ℝ) ≤ s*((v.eval θ).u^2*(z+v.j*M)-v.h*(v.eval θ).u)):
    (v.signedCut c a b s).holds z M:=by
  obtain ⟨L,U⟩:=eval_bounds v low high
  have l:=max_le up.le L
  have u:=U.trans (le_max_right 0 _)
  have ll:=pow_le_pow_left₀ (le_max_left 0 _) l 2
  have uu:=pow_le_pow_left₀ up.le u 2
  have A:=mul_le_mul_of_nonneg_right (scaled_interval (s:ℝ) ll uu).2 zp
  have B:=mul_le_mul_of_nonneg_right (scaled_interval ((s:ℝ)*v.j) ll uu).2 mp
  have D:=(scaled_interval ((s:ℝ)*v.h) l u).1
  unfold SymbolicAncestor.signedCut Inequality.holds
  push_cast
  linarith only [A,B,D,hit]

theorem signed_cut_cases {v:SymbolicAncestor} {c a b:ℚ} {θ z M:ℝ}
    (low:(a:ℝ)≤θ) (high:θ≤b) (zp:0≤z) (mp:0≤M) (g:(v.eval θ).good c z M):
    (v.signedCut c a b 1).holds z M ∨ (v.j<0 ∧ (v.signedCut c a b (-1)).holds z M):=by
  obtain ⟨up,ab,positive⟩:=g
  by_cases sign:0≤v.j
  · left
    apply signed_cut_valid low high zp mp up
    simpa [SymbolicAncestor.eval] using positive (by change 0 ≤ (v.j:ℝ);exact_mod_cast sign)
  · rcases le_abs.mp ab with p|n
    · left;apply signed_cut_valid low high zp mp up
      simpa [SymbolicAncestor.eval] using p
    · right;refine ⟨lt_of_not_ge sign,signed_cut_valid low high zp mp up ?_⟩
      simpa [SymbolicAncestor.eval] using n

#print axioms signed_cut_cases
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
