import PeakTwoSwapOrder
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

theorem merge_positive {a b:Word} (h:0<a.a) (k:0<b.a):0<(a.merge b).a:=
  Nat.add_pos_left (Nat.mul_pos h k) _

theorem bottom_pos {v t:Word} {u l:V} (vp:0<v.a) (tp:0<t.a) (ux:0<u.1) (lx:0<l.1):
    0<bottom v t u l:=by
  have a:0<(sandwich t v).a:=merge_positive (merge_positive tp vp) tp
  have A:0<((sandwich t v).a:ℝ≥0):=by exact_mod_cast a
  have c:0<(applyWord (sandwich t v) u).1:=add_pos_of_pos_of_nonneg (mul_pos A ux) zero_le
  have e:0<Q (applyWord Jump.unit u):=by
    have id:applyWord Jump.unit u=u:=by ext <;> simp [applyWord,Jump.unit]
    rw [id];unfold Q
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos ux) zero_le) zero_le
  exact mul_pos e (add_pos_of_pos_of_nonneg (mul_pos lx c) zero_le)

theorem margin_of_order {u l e:V} {v s t:Word} {h g lam scale_:ℝ≥0}
    (pal:v.a=v.d) (op:(s=A ∧ t=B) ∨ (s=B ∧ t=A))
    (eig:applyWord (v.merge t) e=scaled lam e)
    (refpos:0<bottom v t e e.swap) (pos:0<bottom v t u l)
    (hu:cone h e u) (hl:cone g e.swap l):
    (top v s t u l ≤ scale_*bottom v t u l → lam^2 ≤ h^3*g*scale_) ∧
    (scale_*bottom v t u l ≤ top v s t u l → scale_ ≤ h^3*g*lam^2):=by
  obtain ⟨hi,lo⟩:=palindromic_bounds pal op eig refpos hu hl
  have test:=strict_tests (b:=scale_) pos hi lo
  exact ⟨fun a=>le_of_not_gt (fun bad=>(not_lt_of_ge a) (test.2 bad)),
    fun a=>le_of_not_gt (fun bad=>(not_lt_of_ge a) (test.1 bad))⟩

theorem contact_margin {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun z=>f z-z) x):
    ∃ N:ℕ,∀ n≥N,∀ d:ℕ,let m:=n+(2+d)
      let b:=bit x n
      let v:=digitsMatrix (bit x) (n+2) d
      let t:=swapWord (!b)
      let u:=finalTail x n d
      let l:=boxRow (cellAt x n)
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b → v.a=v.d →
      ∀ z lam h g:ℝ≥0,0<z → applyWord (v.merge t) (1,z)=scaled lam (1,z) →
        cone h (1,z) u → cone g (z,1) l →
        if b then lam^2 ≤ h^3*g*(2:ℝ≥0)^(2+d) else (2:ℝ≥0)^(2+d) ≤ h^3*g*lam^2:=by
  obtain ⟨N,good⟩:=contact_order hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late d
  dsimp only
  intro first second last pal z lam h g zp eig hu hl
  let b:=bit x n
  let v:=digitsMatrix (bit x) (n+2) d
  let t:=swapWord (!b)
  let u:=finalTail x n d
  let l:=boxRow (cellAt x n)
  have op:(swapWord b=A ∧ t=B) ∨ (swapWord b=B ∧ t=A):=by
    dsimp [t];cases b <;> simp [swapWord]
  have vp:0<v.a:=(matrix_scale _ _ _).1
  have tp:0<t.a:=by dsimp [t,swapWord];split <;> decide
  have lx:0<l.1:=by change 0<((cellAt x n).b:ℝ≥0);exact_mod_cast positive n (address x n)
  have pos:=bottom_pos (u:=u) (l:=l) vp tp (show 0<u.1 from zero_lt_one) lx
  have refpos:=bottom_pos (u:=(1,z)) (l:=(z,1)) vp tp (show (0:ℝ≥0)<1 from zero_lt_one) zp
  have cmp:=margin_of_order (scale_:=(2:ℝ≥0)^(2+d)) pal op eig refpos pos hu hl
  have ord:=good n late d first second last
  cases dir:bit x n <;> simp only [dir,Bool.false_eq_true,if_false,if_true] at ord ⊢
  · exact cmp.2 (by simpa [b,t,dir] using ord)
  · exact cmp.1 (by simpa [b,t,dir] using ord)

#print axioms margin_of_order
#print axioms contact_margin
end
end MinkowskiSeparation.Swaps.Distortion

