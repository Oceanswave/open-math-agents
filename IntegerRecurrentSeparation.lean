import SquaredReversalWitness
import RecurrentFiveShears
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

theorem recurring_five_rows {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ m u v:ℕ, T < m ∧ reversedEdge m u ∧ reversedEdge (m+5) v ∧
      (v=u*32 ∨ v=u*32+31) := by
  obtain ⟨h,u,v,late,rfl,rfl,hit⟩:=recurrent_five_block rev T
  exact ⟨_,_,_,late,descent_reversed rev h,by rw [Nat.add_assoc];exact descent_reversed rev (h+5),hit⟩

def rareVertex (Q n j:ℕ):Prop :=
  let v:=vertex n j
  j≤2^n ∧ Q<v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ 29*(v.2*|intGap n j|:ℤ)^2<((2:ℤ)^n)^2

theorem hit_rare {Q n i:ℕ} (late:Q+2^Q≤n+2) (rev:reversedEdge n i) (hit:squaredHit n i) :
    ∃ j∈({i,i+1}:Finset ℕ),rareVertex Q n j := by
  obtain ⟨a,b⟩:=arithmetic_height rev
  have large {q:ℕ} (bound:n+2<q+2^q) : Q < q:=by
    by_contra! small;have := Nat.pow_le_pow_right (n:=2) (by decide) small;omega
  have mono:=point_order (Nat.le_succ i) rev.1
  obtain ⟨sz,L,R,_,_⟩:=rev
  have l:=((bounds_at ..).1.mp L).trans_le mono
  have r:=mono.trans_lt ((bounds_at ..).2.mp R)
  obtain ⟨j,mem,gap⟩:=hit
  refine ⟨j,mem,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨sz.le,large a,L,(bounds_at ..).2.mpr r,gap⟩
  · exact ⟨sz,large b,(bounds_at ..).1.mpr l,R,gap⟩

theorem long_block_witness {Q n u v:ℕ} (late:Q+2^Q≤n) (start:reversedEdge n u)
    (finish:reversedEdge (n+5) v) (hit:v=u*32 ∨ v=u*32+31) :
    ∃ m j:ℕ,rareVertex Q m j := by
  rcases squared_five start finish hit with a|b
  · obtain ⟨j,_,good⟩:=hit_rare (Q:=Q) (by omega) start a
    exact ⟨_,_,good⟩
  · obtain ⟨j,_,good⟩:=hit_rare (Q:=Q) (by omega) finish b
    exact ⟨_,_,good⟩

#print axioms recurring_five_rows
#print axioms long_block_witness
end MinkowskiSeparation.MixedGrowth.Chords

