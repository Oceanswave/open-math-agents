import RecurrentFiveShears
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth
theorem bounded_five_block {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ h u v, T < n+h ∧ n+h+5 ≤ 6300+101*(n+T+6) ∧ u=descent n i h ∧ v=descent n i (h+5) ∧
      (v=u*32 ∨ v=u*32+31) := by
  let N:=6300+101*(n+T+6)
  let H:=max n T+5
  have large:H*100 < N:=by dsimp [H,N];omega
  let k:=N-n
  have lev:n+k=N:=by dsimp [k,N];omega
  have row:reversedEdge N (descent n i k):=lev ▸ descent_reversed rev k
  obtain ⟨bit,rs,pos,len,code⟩:=represent N _ row.1
  have mn:=minimum rs bit pos
  rw [len,code] at mn
  have area:=reversed_edge_area row
  let v:=mesh N (descent n i k)
  change v.b*v.d+_+_ ≤ 2^N at area
  have sq:(min v.b v.d)^2≤v.b*v.d:=by
    rw [pow_two];exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have low:(den rs).2^2 ≤ 4*2^rs.sum:=by rw [←mn,len];change min v.b v.d^2≤_;omega
  have mass:=explicit_threshold pos (by dsimp [N] at len;omega) low
  obtain ⟨m,j,late,stop,parent,hit⟩:=five_prefix rs bit pos (T:=H) (by omega)
  rw [len,code] at parent
  let h:=m-n-5
  have eq:n+h+5=m:=by dsimp [h,H] at *;omega
  have total:h+5+(N-m)=k:=by dsimp [h,k];omega
  have idx:descent n i (h+5)=j:=by
    have c:=descent_parent n i (h+5) (N-m)
    rw [total] at c
    exact c.symm.trans parent
  have prev:=descent_parent n i h 5
  rw [idx] at prev
  change j/32=descent n i h at prev
  exact ⟨h,_,_,by dsimp [H] at late;omega,by change n+h+5 ≤ N;omega,prev,idx.symm,hit⟩

#print axioms bounded_five_block
end MinkowskiSeparation.MixedGrowth.Chords
