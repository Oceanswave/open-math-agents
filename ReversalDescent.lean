import ArithmeticReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh

theorem edge_children {n i:ℕ} (rev:reversedEdge n i):
  (reversedEdge (n+1) (2*i) ∨ reversedEdge (n+1) (2*i+1)) ∧
  ¬(reversedEdge (n+1) (2*i) ∧ reversedEdge (n+1) (2*i+1)):=by
  obtain ⟨fit,lo,hi,up,dn⟩:=rev
  let m:=2*i+1
  have ml:2*i ≤ m:=by dsimp [m];omega
  have mr:m≤2*(i+1):=by dsimp [m];omega
  have bound:2*(i+1)≤2^(n+1):=by rw [pow_succ];omega
  have e (j:ℕ):point (n+1) (2*j)=point n j:=by unfold point;rw [even_vertex]
  have l:5/12 < point (n+1) m:=by
    apply lt_of_lt_of_le _ (point_order ml (mr.trans bound))
    rw [e];exact (bounds_at ..).1.mp lo
  have r:point (n+1) m < 3/7:=by
    apply lt_of_le_of_lt (point_order mr bound) _
    rw [e];exact (bounds_at ..).2.mp hi
  have l':5*(vertex (n+1) m).2 < 12*(vertex (n+1) m).1:=(bounds_at ..).1.mpr l
  have r':7*(vertex (n+1) m).1 < 3*(vertex (n+1) m).2:=(bounds_at ..).2.mpr r
  have neq:=nonzero_vertex (mr.trans bound) (by omega) (by omega)
  have pos:2^(n+1)*(vertex (n+1) (2*i)).1 < 2*i*(vertex (n+1) (2*i)).2:=by
    rw [even_vertex,pow_succ];nlinarith only [up]
  have neg:2*(i+1)*(vertex (n+1) (2*(i+1))).2 < 2^(n+1)*(vertex (n+1) (2*(i+1))).1:=by
    rw [even_vertex,pow_succ];nlinarith only [dn]
  have eq:2*i+1+1=2*(i+1):=by omega
  constructor
  · rcases lt_or_gt_of_ne neq with low|high
    · apply Or.inl
      exact ⟨by omega,by rw [even_vertex];exact lo,r',pos,low⟩
    · apply Or.inr
      refine ⟨by omega, l',?_,high,?_⟩
      · rw [eq,even_vertex];exact hi
      · rw [eq];exact neg
  · rintro ⟨left,right⟩
    exact (not_lt_of_ge left.2.2.2.2.le) right.2.2.2.1

theorem edge_at_all_depths {n i:ℕ} (rev:reversedEdge n i) (k:ℕ):
    ∃ j:ℕ,2^k*i ≤ j ∧ j < 2^k*(i+1) ∧ reversedEdge (n+k) j:=by
  induction k with
  | zero=>exact ⟨i,by simp,by simp,by simpa using rev⟩
  | succ k ih=>
    obtain ⟨j,lo,hi,w⟩:=ih
    have top:2^k*(i+1)=2^k*i+2^k:=by ring
    have a:2^(k+1)*i=2*(2^k*i):=by rw [pow_succ];ring
    have b:2^(k+1)*(i+1)=2*(2^k*(i+1)):=by rw [pow_succ];ring
    rcases (edge_children w).1 with l|r
    · exact ⟨2*j,by omega,by omega,l⟩
    · exact ⟨2*j+1,by omega,by omega,r⟩

theorem no_reversal_iff_unbounded_clear:
    ¬reversedRow ↔ ∀ N:ℕ,∃ n≥N,∀ i:ℕ,¬reversedEdge n i:=by
  rw [integer_row_adjacent]
  constructor
  · intro none N;exact ⟨N,le_rfl,fun i h=>none ⟨N,i,h⟩⟩
  · rintro clear_ ⟨n,i,w⟩
    obtain ⟨m,late,all_⟩:=clear_ n
    obtain ⟨j,_,_,hit⟩:=edge_at_all_depths w (m-n)
    rw [show n+(m-n)=m by omega] at hit
    exact all_ j hit
#print axioms edge_children
#print axioms edge_at_all_depths
#print axioms no_reversal_iff_unbounded_clear
end MinkowskiSeparation.MixedGrowth.Chords

