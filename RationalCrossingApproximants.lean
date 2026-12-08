import DescendingFixedPoint
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem fraction_spacing {p q a b:ℕ} (qp:0<q) (bp:0<b) (h:(p:ℝ)/q<(a:ℝ)/b):
    1/((q:ℝ)*b)≤(a:ℝ)/b-(p:ℝ)/q := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have gap:p*b<a*q:=by exact_mod_cast (div_lt_div_iff₀ Q B).mp h
  have one:(p:ℝ)*b+1≤a*q:=by exact_mod_cast (show p*b+1≤a*q from gap)
  field_simp
  linarith only [one]

theorem rational_same_side {p q a b:ℕ} {x:ℝ} (qp:0<q) (bp:0<b) (small:b≤q)
    (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    (x<(a:ℝ)/b → (p:ℝ)/q≤(a:ℝ)/b) ∧ ((a:ℝ)/b<x → (a:ℝ)/b≤(p:ℝ)/q) := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have BQ:(b:ℝ)≤q:=by exact_mod_cast small
  have small_:|x-(p:ℝ)/q|≤1/(q:ℝ)^2:=(le_div_iff₀ (sq_pos_of_pos Q)).mpr (by linarith only [approx])
  have bound:1/(q:ℝ)^2≤1/((q:ℝ)*b):=one_div_le_one_div_of_le (mul_pos Q B) (by rw [pow_two];gcongr)
  have h:=small_.trans bound
  constructor
  · intro below;by_contra! higher_
    have s:=fraction_spacing bp qp higher_
    rw [mul_comm (b:ℝ) (q:ℝ)] at s
    linarith only [s,below,h,neg_le_abs (x-(p:ℝ)/q)]
  · intro higher_;by_contra! below
    linarith only [fraction_spacing qp bp below,higher_,h,le_abs_self (x-(p:ℝ)/q)]

theorem rational_interior_sum {n i p q:ℕ} (fit:i<2^n) (qp:0<q)
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1))): (mesh n i).b+(mesh n i).d≤q := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have B:0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have D:0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  apply mediant_floor (p:=p) (oriented n i fit)
  · rw [Nat.mul_comm (vertex n i).2 p];exact_mod_cast (div_lt_div_iff₀ B Q).mp inside.1
  · exact_mod_cast (div_lt_div_iff₀ Q D).mp inside.2

theorem keep_approximant_child {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {n i p q:ℕ} (rev:reversedEdge n i) (qp:0<q) {x:ℝ}
    (chosen:x∈Bisection.cell (n+1) (reversedChild n i))
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1)))
    (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    let j:=reversedChild n i
    (∃ t∈({j,j+1}:Finset ℕ),(p:ℝ)/q=point (n+1) t) ∨
      (p:ℝ)/q∈Ioo (point (n+1) j) (point (n+1) (j+1)) := by
  have sum:=rational_interior_sum rev.1 qp inside
  let m:=2*i+1
  have S:(vertex (n+1) m).2≤q:=by dsimp [m];rw [odd_vertex];exact sum
  have sides:=rational_same_side (a:=(vertex (n+1) m).1) qp (positive (n+1) m) S approx
  change (x<point (n+1) m → (p:ℝ)/q≤point (n+1) m) ∧ (point (n+1) m<x → point (n+1) m≤(p:ℝ)/q) at sides
  have ch:reversedEdge (n+1) (reversedChild n i):=child_on_edge rev
  have child: x∈Ioo (point (n+1) (reversedChild n i)) (point (n+1) (reversedChild n i+1)):=(reversed_cell_images hf ch chosen).1
  have even_ (j:ℕ):point (n+1) (2*j)=point n j:=by unfold point;rw [even_vertex]
  by_cases eq:(p:ℝ)/q=point (n+1) m
  · left;unfold reversedChild;split
    · exact ⟨m,by simp [m],eq⟩
    · exact ⟨m,by simp [m],eq⟩
  · right
    unfold reversedChild at child ⊢
    split <;> rename_i dir
    · rw [if_pos dir] at child
      exact ⟨(even_ i).symm ▸ inside.1,(sides.1 child.2).lt_of_ne eq⟩
    · rw [if_neg dir] at child
      have evenR:point (n+1) (2*i+1+1)=point n (i+1):=by rw [show 2*i+1+1=2*(i+1) by omega,even_]
      exact ⟨(sides.2 child.1).lt_of_ne (Ne.symm eq),evenR.symm ▸ inside.2⟩

#print axioms rational_same_side
#print axioms keep_approximant_child
end MinkowskiSeparation.MixedGrowth.Chords

