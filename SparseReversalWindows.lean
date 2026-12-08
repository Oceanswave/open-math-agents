import BoundedReversalRatio
import FixedContactExcluded
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def windowCandidate (m j:ℕ):Prop:=
  let p:=(vertex m j).1
  let q:=(vertex m j).2
  5*q<12*p ∧ 7*p<3*q ∧ m+2<q+2^q ∧
    632461*(q:ℤ)*|intGap m j|<117150*(2:ℤ)^m

instance (m j:ℕ):Decidable (windowCandidate m j):=by unfold windowCandidate;infer_instance

def bandHit (T:ℕ):Bool:=decide (∃m:Fin (200000*T+1), T < m.val ∧ ∃j:Fin (2^m.val+1),windowCandidate m j)

theorem vertex_scaled_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {m j:ℕ} (fit:j≤2^m):
    (vertex m j).2^2*|f (point m j)-point m j|= (vertex m j).2*(|intGap m j|:ℤ)/(2:ℝ)^m:=by
  let q:ℝ:=(vertex m j).2
  let p:ℝ:=(vertex m j).1
  let M:ℝ:=2^m
  have qp:0<q:=by dsimp [q];exact_mod_cast positive m j
  have mp:0<M:=by dsimp [M];positivity
  rw [(mesh_value hf fit).2]
  unfold intGap point
  push_cast
  change q^2*|(j:ℝ)/M-p/q|=q*|j*q-M*p|/M
  rw [show (j:ℝ)/M-p/q=(j*q-M*p)/(M*q) by field_simp,abs_div,abs_of_pos (mul_pos mp qp)]
  field_simp

theorem every_late_band_hits {n i:ℕ} (rev:reversedEdge n i) {T:ℕ} (start:n+100≤T):bandHit T=true:=by
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨k,late,early,j,mem,small⟩:=bounded_small_displacement hf rev T
  let m:=n+k
  let u:=descent n i k
  have edge:reversedEdge m u:=descent_reversed rev k
  change j∈({u,u+1}:Finset ℕ) at mem
  have loc:point m j∈Ioo (5/12:ℝ) (3/7) ∧ j≤2^m ∧ m+2<(vertex m j).2+2^(vertex m j).2:=by
    obtain ⟨l,r,_,_⟩:=(vertex_comparison hf m u (u+1) edge.1.le edge.1).mp edge.2
    have ord:=point_order (Nat.le_succ u) edge.1
    have ht:=arithmetic_height edge
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨⟨l,ord.trans_lt r⟩,edge.1.le,ht.1⟩
    · exact ⟨⟨l.trans_le ord,r⟩,edge.1,ht.2⟩
  apply decide_eq_true
  refine ⟨⟨m,by dsimp [m];omega⟩,late,⟨j,show j < 2^m+1 by omega⟩,?_⟩
  change windowCandidate m j
  have qp:0<((vertex m j).2:ℝ):=by exact_mod_cast positive m j
  have a:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) qp).mp loc.1.1
  have b:=(div_lt_div_iff₀ qp (by norm_num : (0:ℝ)<7)).mp loc.1.2
  have g:=vertex_scaled_gap hf loc.2.1
  change (vertex m j).2^2*|MinkowskiConstruction.minkowski (point m j)-point m j|<_ at small
  rw [g,div_lt_div_iff₀ (by positivity) (by norm_num)] at small
  refine ⟨by exact_mod_cast (by linarith only [a] : (5:ℝ)*(vertex m j).2<12*(vertex m j).1),
    by exact_mod_cast (by linarith only [b] : (7:ℝ)*(vertex m j).1<3*(vertex m j).2),loc.2.2,?_⟩
  exact_mod_cast (by linarith only [small] : (632461:ℝ)*(vertex m j).2*(|intGap m j|:ℤ)<117150*2^m)

theorem five_of_unbounded_clear_bands (clear_:∀N:ℕ,∃T≥N,bandHit T=false):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_no_reversed_edge.mpr
  intro n i w
  obtain ⟨T,late,no⟩:=clear_ (n+100)
  have yes:=every_late_band_hits w late
  simp [no] at yes

#print axioms every_late_band_hits
#print axioms five_of_unbounded_clear_bands
end MinkowskiSeparation.MixedGrowth.Chords

