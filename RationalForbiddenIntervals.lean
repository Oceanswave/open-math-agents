import IrrationalFareyNeighbors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

noncomputable def forbiddenInterval (f:ℝ→ℝ) (p q:ℕ) : Set ℝ :=
  let r:=(p:ℝ)/q
  Ioo (r-1/(q:ℝ)^2) (r+1/(q:ℝ)^2) ∩
    (if r<f r then Iio (f r) else if f r<r then Ioi (f r) else univ)

theorem open_forbidden (f:ℝ→ℝ) (p q:ℕ):IsOpen (forbiddenInterval f p q):=by
  unfold forbiddenInterval
  apply isOpen_Ioo.inter
  split
  · exact isOpen_Iio
  · split
    · exact isOpen_Ioi
    · exact isOpen_univ

theorem forbidden_close {f:ℝ→ℝ} {p q:ℕ} {x:ℝ} (qp:0<q) (hit:x∈forbiddenInterval f p q):
    (q:ℝ)^2*|x-(p:ℝ)/q|<1:=by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  obtain ⟨⟨l,r⟩,_⟩:=hit
  have close:|x-(p:ℝ)/q|<1/(q:ℝ)^2:=abs_lt.mpr ⟨by linarith only [l],by linarith only [r]⟩
  linarith only [(lt_div_iff₀ (sq_pos_of_pos Q)).mp close]

theorem forbidden_of_bad_side {f:ℝ→ℝ} {p q:ℕ} {x:ℝ} (qp:0<q)
    (good:(q:ℝ)^2*|x-(p:ℝ)/q|<1)
    (bad:(x≤(p:ℝ)/q ∧ (p:ℝ)/q<f ((p:ℝ)/q)) ∨ ((p:ℝ)/q≤x ∧ f ((p:ℝ)/q)<(p:ℝ)/q) ∨ f ((p:ℝ)/q)=(p:ℝ)/q):
    x∈forbiddenInterval f p q := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have near:=abs_lt.mp ((lt_div_iff₀ (sq_pos_of_pos Q)).mpr (by linarith only [good] : |x-(p:ℝ)/q| * (q:ℝ)^2<1))
  refine ⟨⟨by linarith only [near.1],by linarith only [near.2]⟩,?_⟩
  rcases bad with ⟨l,r⟩|⟨l,r⟩|same
  · rw [if_pos r];exact l.trans_lt r
  · rw [if_neg (not_lt_of_ge r.le),if_pos r];exact r.trans_le l
  · simp [same]

theorem center_forbidden {f:ℝ→ℝ} (p q:ℕ) (qp:0<q): (p:ℝ)/q∈forbiddenInterval f p q := by
  apply forbidden_of_bad_side qp (by simp)
  rcases lt_trichotomy ((p:ℝ)/q) (f ((p:ℝ)/q)) with a|b|c
  · exact Or.inl ⟨le_rfl,a⟩
  · exact Or.inr (Or.inr b.symm)
  · exact Or.inr (Or.inl ⟨le_rfl,c⟩)

theorem outside_of_inward {f:ℝ→ℝ} {p q:ℕ} {x:ℝ}
    (inward:let r:=(p:ℝ)/q;(r<f r ∧ f r<x) ∨ (x<f r ∧ f r<r)):
    x∉forbiddenInterval f p q := by
  rintro ⟨_,bad⟩
  rcases inward with ⟨a,b⟩|⟨a,b⟩
  · rw [if_pos a] at bad;exact (not_lt_of_ge b.le) bad
  · rw [if_neg (not_lt_of_ge b.le),if_pos b] at bad;exact (not_lt_of_ge a.le) bad

theorem rational_center_large {f:ℝ→ℝ} {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (rat:¬Irrational x) (Q:ℕ):
    ∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈forbiddenInterval f p q := by
  obtain ⟨u,eq⟩:=Classical.not_not.mp rat
  have nonneg:0≤u:=by exact_mod_cast (eq ▸ unit.1 : (0:ℝ)≤u)
  have zp:=Rat.num_nonneg.mpr nonneg
  let a:=u.num.toNat
  let b:=u.den
  have bp:0<b:=u.pos
  have xeq:x=(a:ℝ)/b:=by
    have ca:(u.num.toNat:ℝ)=(u.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg zp)
    rw [←eq,Rat.cast_def];dsimp[a,b];rw [ca]
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have ab:a≤b:=by exact_mod_cast (div_le_one B).mp (xeq ▸ unit.2)
  let t:=Q+1
  have qp:Q < b*t:=(show Q<t by dsimp[t];omega).trans_le (Nat.le_mul_of_pos_left _ bp)
  have same:x=((a*t:ℕ):ℝ)/(b*t:ℕ):=by
    rw [xeq];push_cast
    have tp:0<(t:ℝ):=by dsimp[t];positivity
    field_simp
  exact ⟨a*t,b*t,qp,Nat.mul_le_mul_right _ ab,same ▸ center_forbidden (a*t) (b*t) (by omega)⟩

#print axioms forbidden_close
#print axioms forbidden_of_bad_side
#print axioms rational_center_large
end MinkowskiSeparation.MixedGrowth.Chords

