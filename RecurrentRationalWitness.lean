import RecurrentFiveShears
import ReversedShearBound
import ReversedEndpointDepth
import ExactReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem arbitrarily_late_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ h, T < n+h ∧ endpointHit f 5 (n+h) (descent n i h) := by
  obtain ⟨h,u,v,late,rfl,rfl,same⟩:=recurrent_five_block rev T
  let u:=descent n i h
  let v:=descent n i (h+5)
  have end_:reversedEdge (n+h+5) v:=by rw [Nat.add_assoc];exact descent_reversed rev (h+5)
  have sides:v=u*2^5 ∨ v=u*2^5+(2^5-1):=same
  rcases repeated_children_hit hf (descent_reversed rev h) end_ sides with a|b
  · exact ⟨h,late,a⟩
  · exact ⟨h+5,by omega,by rwa [←Nat.add_assoc]⟩

theorem lift_small_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k n i Q:ℕ}
    (rev:reversedEdge n i) (hit:endpointHit f k n i) (late:Q+2^Q≤n+2) :
    ∃ j∈({i,i+1}:Finset ℕ),let v:=vertex n j
      Q < v.2 ∧ v.1.Coprime v.2 ∧ point n j∈Ioo (5/12:ℝ) (3/7) ∧
      (v.2:ℝ)^2*|f (point n j)-point n j| < 1/Real.sqrt ((k:ℝ)^2+4) := by
  obtain ⟨_,_,a,b⟩:=reversed_height hf rev
  have large {q:ℕ} (bound:n+2 < q+2^q):Q < q:=by
    by_contra! small
    have P:2^q≤2^Q:=Nat.pow_le_pow_right (by decide) small
    omega
  obtain ⟨A,B⟩:=coprime_endpoints (oriented n i rev.1)
  obtain ⟨l,r,_,_⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  have mono:=point_order (Nat.le_succ i) rev.1
  obtain ⟨j,mem,close⟩:=hit
  refine ⟨j,mem,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨large a,A,⟨l,mono.trans_lt r⟩,close⟩
  · exact ⟨large b,B,⟨l.trans_le mono,r⟩,close⟩

theorem recurring_rational {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow) (Q:ℕ):
    ∃ p q:ℕ, Q < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q| < 1/Real.sqrt 29 := by
  obtain ⟨n,i,edge⟩:=integer_row_adjacent.mp rev
  obtain ⟨h,late,hit⟩:=arbitrarily_late_hit hf edge (Q+2^Q)
  obtain ⟨j,_,large,cop,loc,small⟩:=lift_small_vertex (Q:=Q) hf (descent_reversed edge h) hit (by omega)
  exact ⟨_,_,large,cop,loc,by norm_num [point] at small ⊢;exact small⟩

theorem no_reversal_of_eventual_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (floor_:∃ Q:ℕ,∀ p q:ℕ,Q<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
      1/Real.sqrt 29 ≤ (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|) : ¬reversedRow := by
  rintro rev
  obtain ⟨Q,bound⟩:=floor_
  obtain ⟨p,q,large,cop,loc,near⟩:=recurring_rational hf rev Q
  exact (not_lt_of_ge (bound p q large cop loc)) near

#print axioms arbitrarily_late_hit
#print axioms recurring_rational
#print axioms no_reversal_of_eventual_floor
end MinkowskiSeparation.MixedGrowth.Chords

