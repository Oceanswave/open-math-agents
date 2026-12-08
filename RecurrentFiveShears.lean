import ReversedRunAncestors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth

theorem five_suffix (bit:Bool) (r:ℕ) (rs:List ℕ) (many:5≤r) :
    let j:=index bit (r::rs)
    j=(j/32)*32 ∨ j=(j/32)*32+31 := by
  let k:=2^(r-5)
  have kpos:0<k:=Nat.two_pow_pos _
  have power:2^r=32*k:=by dsimp [k];rw [←show (2:ℕ)^5=32 by decide,←pow_add];congr 1;omega
  cases bit <;> simp only [index,Bool.not_false,Bool.not_true,Bool.true_eq,Bool.false_eq_true,if_true,if_false,Nat.add_zero,power]
  · left; rw [show index true rs*(32*k)=32*(index true rs*k) by ring];omega
  · right; rw [show index false rs*(32*k)=32*(index false rs*k) by ring];omega

theorem five_prefix (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r) {T:ℕ} (many:T < long rs) :
    ∃ m j, T < m ∧ m≤rs.sum ∧ index bit rs/2^(rs.sum-m)=j ∧
      (j=(j/32)*32 ∨ j=(j/32)*32+31) := by
  induction rs generalizing bit with
  | nil=>simp [long] at many
  | cons r rs ih=>
    have tail:∀ u∈rs,0<u:=fun u h=>pos u (by simp [h])
    by_cases big:5≤r
    · have mass:long (r::rs)≤(r::rs).sum:=by have:=split_digits (r::rs);omega
      exact ⟨_,_,many.trans_le mass,le_rfl,by simp,five_suffix bit r rs big⟩
    · have same:long (r::rs)=long rs:=by simp [long,show r≤4 by omega]
      obtain ⟨m,j,late,early,par,hit⟩:=ih (!bit) tail (same ▸ many)
      refine ⟨m,j,late,by simp only [List.sum_cons];omega,?_,hit⟩
      rw [show (r::rs).sum-m=r+(rs.sum-m) by simp only [List.sum_cons];omega,
        pow_add,←Nat.div_div_eq_div_mul,run_parent,par]

theorem recurrent_five_block {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ h u v, T < n+h ∧ u=descent n i h ∧ v=descent n i (h+5) ∧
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
  exact ⟨h,_,_,by dsimp [H] at late;omega,prev,idx.symm,hit⟩

#print axioms five_suffix
#print axioms recurrent_five_block
end MinkowskiSeparation.MixedGrowth.Chords

