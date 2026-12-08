import ChordOneCoordinate
import CrossingCensus
open private MinkowskiLocalSlopes.Mesh.Orbit.inherited from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

noncomputable def projective (x : ℝ) : ℝ := x/(1-x)
noncomputable def levelValue (n i : ℕ) : ℝ := (i:ℝ)/2^n

theorem base_weights {n i : ℕ} (fit : i ≤ 2^n) :
    (vertex n i).1=(weights n i).2 ∧ (vertex n i).2=(weights n i).1+(weights n i).2 := by
  have h:=vertex_coordinates 0 0 n i fit
  simp [combine,vertex] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem point_lt_one {n i : ℕ} (fit : i < 2^n) : point n i < 1 := by
  have one:=MinkowskiLocalSlopes.Mesh.Orbit.inherited 0 1 n
  simp only [Nat.zero_add,Nat.mul_one] at one
  calc point n i < point n (2^n):=strict_point_order fit le_rfl
       _ = point 0 1:=one
       _ = 1:=by norm_num [point,vertex]

theorem first_weight_pos {n i : ℕ} (fit : i < 2^n) : 0 < (weights n i).1 := by
  obtain ⟨a,b⟩:=base_weights fit.le
  have h:=point_lt_one fit
  have pos:(0:ℝ) < (vertex n i).2:=by exact_mod_cast positive n i
  have ord: (vertex n i).1 < (vertex n i).2:=by exact_mod_cast (div_lt_one pos).mp h
  omega

theorem coordinate_value {n i : ℕ} (fit : i < 2^n) :
    projective (point n i)=(weights n i).2/( (weights n i).1:ℝ) := by
  obtain ⟨a,b⟩:=base_weights fit.le
  have left_:0 < ((weights n i).1:ℝ):=by exact_mod_cast first_weight_pos fit
  have right_:0 < ((weights n i).1:ℝ)+(weights n i).2:=by positivity
  unfold projective point
  rw [a,b,Nat.cast_add]
  have nz : 1-((weights n i).2:ℝ)/((weights n i).1+(weights n i).2) ≠ 0:=by
    apply (sub_pos.mpr ((div_lt_one right_).mpr (by linarith only [left_]))).ne'
  apply (div_eq_div_iff nz left_.ne').mpr
  field_simp [right_.ne']
  <;> ring

theorem projective_difference {n i j : ℕ} (ifit : i < 2^n) (jfit : j < 2^n) :
    (projective (point n j)-projective (point n i))*((weights n i).1*(weights n j).1:ℝ)
       =(det (weights n i) (weights n j):ℝ) := by
  have ip:0 < ((weights n i).1:ℝ):=by exact_mod_cast first_weight_pos ifit
  have jp:0 < ((weights n j).1:ℝ):=by exact_mod_cast first_weight_pos jfit
  rw [coordinate_value ifit,coordinate_value jfit]
  unfold det;push_cast
  field_simp
  <;> ring

theorem certificate_of_chord {n l j k : ℕ} (lj : l < j) (jk : j < k) (fit : k < 2^n)
    (LJ : projective (point n l) < projective (point n j))
    (JK : projective (point n j) < projective (point n k))
    (fail : (levelValue n j+1/(2:ℝ)^n-levelValue n l)*(projective (point n k)-projective (point n l)) <
      (levelValue n k-levelValue n l)*(projective (point n j)-projective (point n l))) :
    above n l j k := by
  let L:=weights n l;let J:=weights n j;let R:=weights n k
  let rl:=projective (point n l);let rj:=projective (point n j);let rk:=projective (point n k)
  have lf:=lj.trans (jk.trans fit)
  have jf:=jk.trans fit
  have lp:0 < (L.1:ℝ):=by exact_mod_cast first_weight_pos lf
  have jp:0 < (J.1:ℝ):=by exact_mod_cast first_weight_pos jf
  have rp:0 < (R.1:ℝ):=by exact_mod_cast first_weight_pos fit
  have W: (rj-rl)*((L.1:ℝ)*J.1)=(det L J:ℝ):=projective_difference lf jf
  have V: (rk-rl)*((L.1:ℝ)*R.1)=(det L R:ℝ):=projective_difference lf fit
  have E: (rk-rj)*((J.1:ℝ)*R.1)=(det J R:ℝ):=projective_difference jf fit
  apply (above_iff_one ..).mpr
  refine ⟨lj,jk,fit.le,?_,?_,?_⟩
  · have h:0 < (det L J:ℝ):=W ▸ mul_pos (sub_pos.mpr LJ) (mul_pos lp jp)
    exact_mod_cast h
  · have h:0 < (det J R:ℝ):=E ▸ mul_pos (sub_pos.mpr JK) (mul_pos jp rp)
    exact_mod_cast h
  · change ((j:ℤ)+1-l)*det L R*J.1 < ((k:ℤ)-l)*det L J*R.1
    have mp:0 < (2:ℝ)^n:=by positivity
    change ((j:ℝ)/2^n+1/2^n-l/2^n)*(rk-rl) < ((k:ℝ)/2^n-l/2^n)*(rj-rl) at fail
    have cleared:=mul_lt_mul_of_pos_right fail mp
    field_simp at cleared
    have cmp:((j:ℝ)+1-l)*(rk-rl) < ((k:ℝ)-l)*(rj-rl):=by linarith only [cleared]
    have gain:=mul_lt_mul_of_pos_right cmp (mul_pos lp (mul_pos jp rp))
    have res:((j:ℝ)+1-l)*(det L R)*J.1 < ((k:ℝ)-l)*(det L J)*R.1:=by
      rw [←V,←W]
      linarith only [gain]
    exact_mod_cast res

#print axioms certificate_of_chord
end MinkowskiSeparation.MixedGrowth.Chords

