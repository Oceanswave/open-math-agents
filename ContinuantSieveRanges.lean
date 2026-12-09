import PhaseLatticeSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
def sieveCap:ℕ:=1000000000000000
def blockPass (start len:ℕ):Bool := (List.range len).all (fun i=>slicePass sieveCap (start+i))
theorem block_sound {a k:ℕ} (hit:blockPass a k=true) {m:ℕ} (L:a ≤ m) (U:m < a+k) :
    slicePass sieveCap m=true:=by
  have H:=List.all_eq_true.mp hit (m-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le L] at H

theorem odd_part_of_sieve {b h t r:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (factor:qden b h=2^t*r) (odd:Odd r) {limit rows:ℕ} (cap:limit ≤ sieveCap)
    (room:115756295527*limit < (400*147573952589676412928)*rows)
    (checked:∀m:ℕ,m < rows → slicePass sieveCap m=true) : limit < r:=by
  by_contra! small
  obtain ⟨k,e,S⟩:=primitive_scale D.packet factor odd
  obtain ⟨m,j,R,E,lo,hi,bound⟩:=lattice_coordinates fl D S
  have mr:m < rows:=by omega
  have no:=slice_elim (checked m mr) lo hi
  have yes:=passes_necessary_tests fl D odd S (small.trans cap) R E
  simp_all

end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
