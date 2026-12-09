import RationalBarrier
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def envelopeCell (a b u v:ℕ) (s:Box):Bool:=
  decide (s.c*b*v*s.m ≤ a*s.d*v*s.m+u*b*s.j*s.d)

def envelopeTree (a b u v:ℕ) : ℕ→Box→Bool
  | 0,s=>envelopeCell a b u v s
  | k+1,s=>envelopeCell a b u v s || (envelopeTree a b u v k s.left && envelopeTree a b u v k s.right)

private theorem cell_upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n j a b u v:ℕ}
    (sz:j<2^n) (bp:0<b) (vp:0<v) (ok:envelopeCell a b u v (mesh n j)=true)
    {x:ℝ} (inUnit:x∈Icc (0:ℝ) 1) (L:point n j≤x) (R:x≤point n (j+1)) :
    x ≤ (a:ℝ)/b+((u:ℝ)/v)*f x := by
  obtain ⟨inL,eq⟩:=mesh_value hf sz.le
  have below:=Orbit.increasing hf inL inUnit L
  rw [eq] at below
  apply R.trans
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left below (by positivity : 0≤(u:ℝ)/v)))
  let d:ℕ:=(vertex n (j+1)).2
  let c:ℕ:=(vertex n (j+1)).1
  have dp:0<d:=positive n (j+1)
  have G:c*b*v*2^n≤a*d*v*2^n+u*b*j*d:=of_decide_eq_true ok
  have H:(c:ℝ)*b*v*2^n≤(a:ℝ)*d*v*2^n+(u:ℝ)*b*j*d:=by exact_mod_cast G
  change (c:ℝ)/d≤_
  have D:0<(d:ℝ):=by exact_mod_cast dp
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have V:0<(v:ℝ):=by exact_mod_cast vp
  field_simp
  nlinarith only [H]

theorem envelope_sound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b u v:ℕ}
    (bp:0<b) (vp:0<v) {x:ℝ} (inUnit:x∈Icc (0:ℝ) 1)
    (k n j:ℕ) (sz:j<2^n) (L:point n j≤x) (R:x≤point n (j+1))
    (H:envelopeTree a b u v k (mesh n j)=true) : x≤(a:ℝ)/b+((u:ℝ)/v)*f x := by
  induction k generalizing n j with
  | zero=>exact cell_upper hf sz bp vp H inUnit L R
  | succ k ih=>
    change (_ || (_ && _))=true at H
    rw [Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with h|⟨l,r⟩
    · exact cell_upper hf sz bp vp h inUnit L R
    rw [←mesh_left] at l
    rw [←mesh_right] at r
    have ev (i:ℕ):point (n+1) (2*i)=point n i:=by simp [point,even_vertex]
    by_cases left:x≤point (n+1) (2*j+1)
    · exact ih (n+1) (2*j) (by rw [pow_succ];omega) ((ev _).trans_le L) left l
    · apply ih (n+1) (2*j+1) (by rw [pow_succ];omega) (le_of_not_ge left) _ r
      rwa [show 2*j+1+1=2*(j+1) by omega,ev]

theorem global_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b u v k:ℕ}
    (bp:0<b) (vp:0<v) (cert:envelopeTree a b u v k root=true) {x:ℝ} (hx:x∈Icc (0:ℝ) 1):
    x ≤ (a:ℝ)/b+((u:ℝ)/v)*f x := by
  exact envelope_sound hf bp vp hx k 0 0 (by decide) (by simpa [point,vertex] using hx.1)
    (by simpa [point,vertex] using hx.2) cert
#print axioms global_envelope
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
