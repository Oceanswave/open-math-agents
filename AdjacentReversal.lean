import ReversalSpan
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection

def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1

theorem adjacent_change {P:ℕ→Prop} {i j:ℕ} (lt:i < j) (left:P i) (right:¬P j):
    ∃ k:ℕ,i≤k ∧ k < j ∧ P k ∧ ¬P (k+1):=by
  induction j,lt using Nat.le_induction with
  | base=>exact ⟨i,by omega,by omega,left,right⟩
  | succ j bound ih=>
    by_cases now:P j
    · exact ⟨j,by omega,by omega,now,right⟩
    · obtain ⟨k,l,h,a,b⟩:=ih now
      exact ⟨k,l,by omega,a,b⟩

theorem row_adjacent {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    reversedRow ↔ ∃ n i:ℕ,reversedEdge n i:=by
  constructor
  · rintro ⟨n,i,j,ij,fit,cert⟩
    obtain ⟨lo,hi,pos,neg⟩:=(vertex_comparison hf n i j (by omega) fit).mp cert
    let P:=fun k=>point n k  <  f (point n k)
    obtain ⟨k,ik,kj,up,down⟩:=adjacent_change (P:=P) ij pos (not_lt_of_ge neg.le)
    have a:=lo.trans_le (point_order ik (by omega))
    have b:point n (k+1) < 3/7:=(point_order (by omega : k+1≤j) fit).trans_lt hi
    have neq:f (point n (k+1))≠point n (k+1):=by
      intro equal
      have before:point n k ≤ point n (k+1):=point_order (by omega) (by omega)
      have inside:point n (k+1)∈Ioo (0:ℝ) (1/2):=by constructor  <;> linarith
      exact Orbit.no_left_dyadic hf inside equal n (k+1) (equal.symm.trans (mesh_value hf (by omega : k+1≤2^n)).2)
    have strict:f (point n (k+1)) < point n (k+1):=lt_of_le_of_ne (le_of_not_gt down) neq
    exact ⟨n,k,by omega,(vertex_comparison hf n k (k+1) (by omega) (by omega)).mpr ⟨a,b,up,strict⟩⟩
  · rintro ⟨n,i,lt,rest⟩
    exact ⟨n,i,i+1,by omega,by omega,rest⟩

theorem deficit_area {M i a b c d:ℕ} (det:b*c=a*d+1)
    (left:M*a < i*b) (right:(i+1)*d < M*c):
    b*d+b+d ≤ M:=by
  have du:d*(M*a+1) ≤ d*(i*b):=Nat.mul_le_mul_left _ left
  have bv:b*((i+1)*d+1) ≤ b*(M*c):=Nat.mul_le_mul_left _ right
  have equal:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [du,bv,equal]

theorem reversed_edge_area {n i:ℕ} (rev:reversedEdge n i):
    let b:=(vertex n i).2
    let d:=(vertex n (i+1)).2
    b*d+b+d ≤ 2^n:=
  deficit_area (oriented n i rev.1) rev.2.2.2.1 rev.2.2.2.2

#print axioms row_adjacent
#print axioms deficit_area
#print axioms reversed_edge_area
end MinkowskiSeparation.MixedGrowth.Chords

