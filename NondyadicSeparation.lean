import NondyadicShadow
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820
private theorem align {n p q i:ℕ} {x:ℝ} (qp:0 < q) (nondiv:¬q∣2^n*p)
    (lo:(i:ℝ) ≤ 2^n*x) (up:(2:ℝ)^n*x ≤ i+1)
    (near:|x-(p:ℝ)/q| < 1/((q:ℝ)*2^n)) : i=idx p q n:=by
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have M:0 < (2:ℝ)^n:=by positivity
  have gap:|(x-(p:ℝ)/q)*((q:ℝ)*2^n)| < 1:=by
    rw [abs_mul,abs_of_pos (mul_pos qr M)]
    exact (lt_div_iff₀ (mul_pos qr M)).mp near
  have scale:(x-(p:ℝ)/q)*((q:ℝ)*2^n) = (2:ℝ)^n*x*q-2^n*p:=by field_simp <;> ring
  rw [scale] at gap
  obtain ⟨gl,gu⟩:=abs_lt.mp gap
  have left:i*q ≤ 2^n*p:=by
    by_contra! bad
    have badR : (2:ℝ)^n*p+1 ≤ (i:ℝ)*q:=by exact_mod_cast bad
    linarith only [mul_le_mul_of_nonneg_right lo qr.le,badR,gu]
  have right:2^n*p ≤ (i+1)*q:=by
    by_contra! bad
    have badR : ((i:ℝ)+1)*q+1 ≤ (2:ℝ)^n*p:=by exact_mod_cast bad
    linarith only [mul_le_mul_of_nonneg_right up qr.le,badR,gl]
  have strict:2^n*p < (i+1)*q:=lt_of_le_of_ne right (fun eq=>nondiv (eq ▸ dvd_mul_left q (i+1)))
  exact (Nat.div_eq_of_lt_le left strict).symm

private theorem cell_encloses {n i:ℕ} {x:ℝ} (left:point n i ≤ x) (right:x ≤ point n (i+1))
    (lo:(i:ℝ) ≤ 2^n*x) (up:(2:ℝ)^n*x ≤ i+1) :
    let s:=mesh n i
    s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m:=by
  dsimp only
  have b:0 < ((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have d:0 < ((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have M:0 < (2:ℝ)^n:=by positivity
  have low:=(div_le_iff₀ b).mp left
  have high:=(le_div_iff₀ d).mp right
  constructor
  · change (vertex n i).1*2^n ≤ (i+1)*(vertex n i).2
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right low M.le,mul_le_mul_of_nonneg_right up b.le] :
      ((vertex n i).1:ℝ)*2^n ≤ ((i:ℝ)+1)*(vertex n i).2)
  · change i*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*2^n
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right high M.le,mul_le_mul_of_nonneg_right lo d.le] :
      (i:ℝ)*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*(2:ℝ)^n)

theorem fixed_separation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (fixed:f x=x) {p q e:ℕ} (qp:0 < q) (fit:p < q) (large:q < 2^e)
    (four:4 ≤ e) (nd:∀ n:ℕ,¬q∣2^n*p) :
    1/((q:ℝ)*2^(e*e)) ≤ |x-(p:ℝ)/q|:=by
  by_contra! near
  obtain ⟨i,_,left,right,lo,up⟩:=locate hf hx (e*e)
  rw [fixed] at lo up
  have eq:=align qp (nd _) lo up near
  subst i
  exact nondyadic_diagonal qp fit large four nd (cell_encloses left right lo up)

theorem rational_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q e:ℕ}
    (qp:0 < q) (fit:p < q) (large:q < 2^e) (nd:∀ n:ℕ,¬q∣2^n*p) :
    1/((q:ℝ)*2^(e*e)) ≤ |f ((p:ℝ)/q)-(p:ℝ)/q|:=by
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have mem:(p:ℝ)/q∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one qr).mpr (by exact_mod_cast fit.le)⟩
  by_contra! near
  let n:=e*e
  obtain ⟨i,hi,left,right,lo,up⟩:=locate hf mem n
  have eq:=align qp (nd _) lo up near
  subst i
  let i:=idx p q n
  have bp:0 < ((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dp:0 < ((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have l: (vertex n i).1*q ≤ (vertex n i).2*p:=by
    have h:=(div_le_div_iff₀ bp qr).mp left
    exact_mod_cast (le_trans h (le_of_eq (mul_comm _ _)))
  have r: p*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*q:=by
    exact_mod_cast (div_le_div_iff₀ qr dp).mp right
  have small:=closed_den (oriented n i hi) qp l r
  have big:=all_den_grow qp large nd e
  exact (not_lt_of_ge (big.trans small)) large
#print axioms fixed_separation
#print axioms rational_displacement
end MinkowskiSeparation.Shadow

