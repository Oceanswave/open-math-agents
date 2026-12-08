import IntegerRigidityThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def rigidRare (Q n j:ℕ):Prop :=
  let v:=vertex n j
  j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ scoreHit n j

theorem large_ratio_witness {Q n i:ℕ} (late:Q+2^Q≤n) (rev:reversedEdge n i) (wide:wideInteger n i):
    ∃ j∈({i,i+1}:Finset ℕ),rigidRare Q n j := by
  obtain ⟨a,b⟩:=arithmetic_height rev
  have large {q:ℕ} (bound:n+2 < q+2^q) : Q < q:=by
    by_contra! small;have P:2^q≤2^Q:=Nat.pow_le_pow_right (by decide) small;omega
  have mono:=point_order (Nat.le_succ i) rev.1
  obtain ⟨j,mem,gap⟩:=integer_score_hit rev wide
  obtain ⟨sz,L,R,_,_⟩:=rev
  have l:=((bounds_at ..).1.mp L).trans_le mono
  have r:=mono.trans_lt ((bounds_at ..).2.mp R)
  refine ⟨j,mem,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨sz.le,large a,L,(bounds_at ..).2.mpr r,gap⟩
  · exact ⟨sz,large b,(bounds_at ..).1.mpr l,R,gap⟩
#print axioms large_ratio_witness
end MinkowskiSeparation.MixedGrowth.Chords

