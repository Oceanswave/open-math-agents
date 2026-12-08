import ReversedEndpointBalance
open private MinkowskiLocalSlopes.Mesh.Orbit.den_sum from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem rational_dyadic_spacing {p q J N:ℕ} (qp:0<q) (different:(J:ℝ)/2^N≠(p:ℝ)/q):
    1/((q:ℝ)*2^N) ≤ |(J:ℝ)/2^N-(p:ℝ)/q| := by
  have qpos:0<(q:ℝ):=by exact_mod_cast qp
  have D:0<(2:ℝ)^N:=by positivity
  have ne:J*q≠p*2^N:=by
    intro eq
    exact different ((div_eq_div_iff D.ne' qpos.ne').mpr (by exact_mod_cast eq))
  have h:1 ≤ |(J:ℝ)*q-p*2^N|:=by
    rcases lt_or_gt_of_ne ne with h|h
    · have z:J*q+1≤p*2^N:=h
      have cast: (J:ℝ)*q+1≤p*2^N:=by exact_mod_cast z
      exact (le_abs.mpr (Or.inr (by linarith only [cast])))
    · have z:p*2^N+1≤J*q:=h
      have cast:(p:ℝ)*2^N+1≤J*q:=by exact_mod_cast z
      exact (le_abs.mpr (Or.inl (by linarith only [cast])))
  have eq_:(J:ℝ)/2^N-(p:ℝ)/q=(J*q-p*2^N)/(q*2^N:ℝ):=by field_simp
  rw [eq_,abs_div,abs_of_pos (mul_pos qpos D)]
  exact div_le_div_of_nonneg_right h (mul_pos qpos D).le

theorem opposite_below_image_scale {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {p q d:ℕ} (qp:0<q) (dp:0<d) (pq:p≤q) (ne:f ((p:ℝ)/q)≠(p:ℝ)/q)
    (inside:|f ((p:ℝ)/q)-(p:ℝ)/q| < 1/((q:ℝ)*d)) :
    d < 2^(Orbit.question p q).2 := by
  have eqf:=Orbit.question_eq hf p q qp pq
  rw [eqf] at ne inside
  change (↑(Orbit.question p q).1:ℝ)/2^(Orbit.question p q).2≠_ at ne
  have lo:=rational_dyadic_spacing qp ne
  have closer:=lo.trans_lt inside
  have qpos:0<(q:ℝ):=by exact_mod_cast qp
  have dpos:0<(d:ℝ):=by exact_mod_cast dp
  have M:0<(2:ℝ)^(Orbit.question p q).2:=by positivity
  have less:(q:ℝ)*d<q*2^(Orbit.question p q).2:=
    (one_div_lt_one_div (mul_pos qpos M) (mul_pos qpos dpos)).mp closer
  exact_mod_cast (lt_of_mul_lt_mul_left less qpos.le)

theorem reversed_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i):
    let v:=vertex n i
    let w:=vertex n (i+1)
    w.2 < 2^(Orbit.question v.1 v.2).2 ∧ v.2 < 2^(Orbit.question w.1 w.2).2 ∧
      n+2 < v.2+2^v.2 ∧ n+2 < w.2+2^w.2 := by
  let v:=vertex n i
  let w:=vertex n (i+1)
  have vp:0<v.2:=positive n i
  have wp:0<w.2:=positive n (i+1)
  have bounds {m j:ℕ} (fit:j≤2^m) : (vertex m j).1≤(vertex m j).2:=by
    have u:point m j≤1:=(mesh_value hf fit).1.2
    have q:0<((vertex m j).2:ℝ):=by exact_mod_cast positive m j
    exact_mod_cast (div_le_one q).mp u
  obtain ⟨_,_,a,b⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  have sum:=reverse_error_sum hf rev
  have gap:0<1/(2:ℝ)^n:=by positivity
  have A: |f (point n i)-point n i| < 1/((v.2:ℝ)*w.2):=by
    linarith only [sum,abs_nonneg (f (point n (i+1))-point n (i+1)),gap]
  have B: |f (point n (i+1))-point n (i+1)| < 1/((w.2:ℝ)*v.2):=by
    rw [mul_comm (w.2:ℝ) (v.2:ℝ)]
    linarith only [sum,abs_nonneg (f (point n i)-point n i),gap]
  have X:=opposite_below_image_scale hf vp wp (bounds rev.1.le) a.ne' A
  have Y:=opposite_below_image_scale hf wp vp (bounds rev.1) b.ne B
  have x:w.2 < 2^v.2:=X.trans_le (Nat.pow_le_pow_right (by decide) (MinkowskiSeparation.Strong.depth_le _ _))
  have y:v.2 < 2^w.2:=Y.trans_le (Nat.pow_le_pow_right (by decide) (MinkowskiSeparation.Strong.depth_le _ _))
  have add:n+2≤v.2+w.2:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n i rev.1
  exact ⟨X,Y,(show n+2 < v.2+2^v.2 by omega),(show n+2 < w.2+2^w.2 by omega)⟩

#print axioms rational_dyadic_spacing
#print axioms opposite_below_image_scale
#print axioms reversed_height
end MinkowskiSeparation.MixedGrowth.Chords

