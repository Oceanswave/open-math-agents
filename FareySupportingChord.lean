import FareyChordCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def above (N l j k:ℕ):Prop:=
  let L:=weights N l; let J:=weights N j; let R:=weights N k
  let a:=((j:ℤ)+1-l)*det L R; let b:=((k:ℤ)-l)*det L J
  l < j ∧ j < k ∧ k≤2^N ∧ 0 < det L J ∧ 0 < det J R ∧
    a*J.1 < b*R.1 ∧ a*J.2 ≤ b*R.2

instance (N l j k:ℕ):Decidable (above N l j k):=by unfold above;infer_instance

theorem chord_slope {m i N l j k:ℕ} (fit:i < 2^m) (check_:above N l j k):
    let P:=fun v=>point (m+N) (2^N*i+v)
    P l < P j ∧ P j < P k ∧ ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l):=by
  obtain ⟨lj,jk,limit,dl,dj,left_,right_⟩:=check_
  let U:=2^N*i
  let P:=fun v=>point (m+N) (U+v)
  let D:=fun v:ℕ=>((vertex (m+N) (U+v)).2:ℝ)
  let L:=weights N l;let J:=weights N j;let R:=weights N k
  let A:ℝ:=((j:ℝ)+1-l)*det L R;let B:ℝ:=((k:ℝ)-l)*det L J
  have leftR:A*J.1 < B*R.1:=by dsimp [A,B,L,J,R];exact_mod_cast left_
  have rightR:A*J.2≤B*R.2:=by dsimp [A,B,L,J,R];exact_mod_cast right_
  let p:=vertex m i;let q:=vertex m (i+1)
  have weights_ (v:ℕ) (hv:v≤2^N):D v=(weights N v).1*p.2+(weights N v).2*q.2:=by
    dsimp [D,U,p,q];rw [vertex_coordinates _ _ _ _ hv];simp [combine]
  have strict:A*D j < B*D k:=by
    rw [weights_ j (by omega),weights_ k limit]
    have g:=mul_lt_mul_of_pos_right leftR (show 0 < (p.2:ℝ) by exact_mod_cast positive m i)
    have h:=mul_le_mul_of_nonneg_right rightR (show 0≤(q.2:ℝ) by positivity)
    change A*(J.1*p.2+J.2*q.2) < B*(R.1*p.2+R.2*q.2)
    linarith only [g,h]
  have denpos (v:ℕ):0 < D v:=by dsimp [D];exact_mod_cast positive (m+N) (U+v)
  have w (a b:ℕ) (ha:a≤2^N) (hb:b≤2^N):
      (P b-P a)*(D a*D b)=(det (weights N a) (weights N b):ℝ):=point_coordinates fit ha hb
  have W:=w l j (by omega) (by omega)
  have V:=w l k (by omega) limit
  have E:=w j k (by omega) limit
  have grow {a b:ℕ} (h:0 < (P b-P a)*(D a*D b)):P a < P b:=
    sub_pos.mp ((mul_pos_iff_of_pos_right (mul_pos (denpos _) (denpos _))).mp h)
  refine ⟨grow (W ▸ (by exact_mod_cast dl)),grow (E ▸ (by exact_mod_cast dj)),?_⟩
  change ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l)
  change (((j:ℝ)+1-l)*_) *D j < (((k:ℝ)-l)*_)*D k at strict
  change _=(det L J:ℝ) at W;change _=(det L R:ℝ) at V
  rw [←V,←W] at strict
  apply (mul_lt_mul_iff_left₀ (mul_pos (mul_pos (denpos l) (denpos j)) (denpos k))).mp
  linarith only [strict]

theorem chord_excludes {a b c L J K M z:ℝ} (ab:a < b) (bc:b < c)
    (left_:z+L≤M*a) (right_:z+K≤M*c) (upper:M*b < z+J+1)
    (slope:(J+1-L)*(c-a) < (K-L)*(b-a)):False:=by
  have h:=mul_le_mul_of_nonneg_right left_ (sub_nonneg.mpr bc.le)
  have g:=mul_le_mul_of_nonneg_right right_ (sub_nonneg.mpr ab.le)
  have v:=mul_lt_mul_of_pos_right upper (sub_pos.mpr (ab.trans bc))
  linarith only [h,g,v,slope]

#print axioms chord_slope
#print axioms chord_excludes
end MinkowskiSeparation.MixedGrowth.Chords

