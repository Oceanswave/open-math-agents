import BirthFanEdges
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem interior_indices {k i:ℕ} (hit:reversedEdge (5+k) i):
    13*2^k < i ∧ i+1<14*2^k := by
  have mem:=mem_reversedEdges.mpr hit
  rw [←falls_are_reversals] at mem
  obtain ⟨w,left,right⟩:=Finset.mem_filter.mp mem
  obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp w
  obtain ⟨l,r⟩:=seed_signs k
  exact ⟨lo.lt_of_ne (fun eq=>l (eq ▸ left)),(show i+1≤14*2^k by omega).lt_of_ne (fun eq=>right (eq ▸ r))⟩

theorem older_anchor {k i:ℕ} (hit:reversedEdge (5+k) i):
    ∃ b h t:ℕ,∃ side:Bool,inner b h ∧ 0<t ∧ k=b+1+t ∧ edgeAt b h side t := by
  obtain ⟨lo,hi⟩:=interior_indices hit
  rcases Nat.mod_two_eq_zero_or_one i with even|odd
  · obtain ⟨b,h,t,w,eq,center⟩:=index_birth lo (by omega : i<14*2^k)
    have tp:0<t:=by
      by_contra! z
      have e:t=0:=by omega
      simp [e,anchor] at center
      omega
    refine ⟨b,h,t,true,w,tp,eq,?_⟩
    change reversedEdge (level b+t) (2^t*anchor h)
    simpa only [center,eq,level,Nat.add_assoc] using hit
  · obtain ⟨b,h,t,w,eq,center⟩:=index_birth (lo.trans (Nat.lt_succ_self _)) hi
    have tp:0<t:=by
      by_contra! z
      have e:t=0:=by omega
      simp [e,anchor] at center
      omega
    refine ⟨b,h,t,false,w,tp,eq,?_⟩
    change reversedEdge (level b+t) (2^t*anchor h-1)
    rw [←center,show i+1-1=i by omega,level,Nat.add_assoc (5:ℕ),←eq]
    exact hit

theorem reversed_iff_critical_birth:
    reversedRow ↔ ∃ b h:ℕ,∃ w:inner b h,∃ side:Bool,edgeAt b h side (critical b h side w) := by
  classical
  constructor
  · intro present
    obtain ⟨n,i,rev⟩:=integer_row_adjacent.mp present
    have has:∃ k:ℕ,∃ j:ℕ,reversedEdge (5+k) j:=by
      obtain ⟨j,_,_,yes⟩:=edge_at_all_depths rev 5
      exact ⟨n,j,by simpa only [Nat.add_comm] using yes⟩
    let k:=Nat.find has
    obtain ⟨j,yes⟩:=Nat.find_spec has
    obtain ⟨b,h,t,side,w,tp,eq,hit⟩:=older_anchor yes
    have later_:edgeAt b h side (critical b h side w):=by
      rcases test_either w side hit with early|peak_
      · have prev: b+1 < Nat.find has:=by omega
        apply False.elim (Nat.find_min has prev ?_)
        exact ⟨_,early⟩
      · exact peak_
    exact ⟨b,h,w,side,later_⟩
  · rintro ⟨b,h,w,s,hit⟩
    exact integer_row_adjacent.mpr ⟨_,_,hit⟩

theorem reversed_iff_critical_gap:
    reversedRow ↔ ∃ b h:ℕ,∃ w:inner b h,∃ side:Bool,
      0<signedDisp b h side ∧ signedDisp b h side <
      gap (qden b h) (dden b h side) (2^level b) (critical b h side w) := by
  rw [reversed_iff_critical_birth]
  exact exists_congr (fun b=>exists_congr (fun h=>exists_congr (fun w=>exists_congr (fun s=>edgeAt_iff w s _))))

#print axioms older_anchor
#print axioms reversed_iff_critical_birth
#print axioms reversed_iff_critical_gap
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

