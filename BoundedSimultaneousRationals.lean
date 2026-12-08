import SparseReversalWindows
import DescendingDiophantineBounds
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem bounded_simultaneous_at_edge {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (fixed:f x=x) (inside:x∈Bisection.cell n i) (wide:¬narrowRatio (781/150) n i):
    ∃ j∈({i,i+1}:Finset ℕ),let r:=point n j;let q:ℝ:=(vertex n j).2
      |f r-r| < |x-r| ∧ q^2*|x-r|≤117150/632461 := by
  obtain ⟨a,b,c,d⟩:=endpoint_toward hf fixed rev inside
  have bp:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have sum:|x-point n i|+|x-point n (i+1)|=1/((vertex n i).2*(vertex n (i+1)).2:ℝ):=by
    rw [abs_of_pos (sub_pos.mpr (a.trans b)),abs_of_neg (sub_neg.mpr (c.trans d)),←width n i rev.1];ring
  rcases balanced_root_bound bp dp sum (bounded_endpoint_shape wide) with L|R
  · exact ⟨i,by simp,(inward_improves (Or.inl ⟨a,b⟩)).2.1,L⟩
  · exact ⟨i+1,by simp,(inward_improves (Or.inr ⟨c,d⟩)).2.1,R⟩

theorem bounded_simultaneous_rationals {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) :
    ∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ ∀ Q:ℕ,∃ p q:ℕ,Q < q ∧ p.Coprime q ∧
      (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧ |f ((p:ℝ)/q)-(p:ℝ)/q| < |x-(p:ℝ)/q| ∧
      (q:ℝ)^2*|x-(p:ℝ)/q|≤117150/632461 := by
  obtain ⟨x,⟨fx,path⟩,_⟩:=descending_fixed hf rev
  refine ⟨x,(reversed_cell_images hf rev (path 0)).2.1,fx,?_⟩
  intro Q
  obtain ⟨k,late,_,wide⟩:=bounded_wide_ratio rev (Q+2^Q)
  let m:=n+k;let u:=descent n i k
  have w:reversedEdge m u:=descent_reversed rev k
  obtain ⟨j,mem,near,cap⟩:=bounded_simultaneous_at_edge hf w fx (path k) wide
  obtain ⟨copL,copR⟩:=coprime_endpoints (oriented m u w.1)
  obtain ⟨l,r,_,_⟩:=(vertex_comparison hf m u (u+1) w.1.le w.1).mp w.2
  have size:=arithmetic_height w
  have large {q:ℕ} (sz:m+2 < q+2^q):Q < q:=by
    by_contra! low;have P:2^q≤2^Q:=Nat.pow_le_pow_right (by decide) low;dsimp[m] at sz;omega
  have mono:=point_order (Nat.le_succ u) w.1
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨_,_,large size.1,copL,⟨l,mono.trans_lt r⟩,near,cap⟩
  · exact ⟨_,_,large size.2,copR,⟨l.trans_le mono,r⟩,near,cap⟩

#print axioms bounded_simultaneous_rationals
#print axioms every_late_band_hits
#print axioms five_of_unbounded_clear_bands
end MinkowskiSeparation.MixedGrowth.Chords
