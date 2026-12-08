import RauzyReturnWalks
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

theorem legal_return_coding {α:ℝ} (x:FareyBracket α) (irr:Irrational α)
    (kp:0<x.a+x.b) (kl:x.a+x.b<(x.m+x.n:ℕ)) (mh:2≤x.m)
    {Q:ℕ→ℤ} (legal:shortCounts α Q (x.m+x.n)):
    ∃H:ℕ→ℤ,Walk (x.a+x.b) (x.m+x.n:ℕ) H ∧
      (∀z t:ℕ,t<x.m+x.n → profile (x.a+x.b) (x.m+x.n:ℕ) (H z) t=subcounts Q z t) ∧
      (∀z:ℕ,∃j<x.m+x.n,central (x.a+x.b) (H (z+j))) ∧
      ∀z:ℕ,central (x.a+x.b) (H z) →
        ∃r:ℕ,central (x.a+x.b) (H (z+r)) ∧
          (∀j:ℕ,0<j → j<r → ¬central (x.a+x.b) (H (z+j))) ∧
          ((H z=x.a+x.b ∧ r=x.m ∧ ∀t≤r,subcounts Q z t=(((t:ℤ)+1)*x.a-1)/x.m) ∨
          (H z=x.a+x.b-1 ∧ r=x.n ∧ ∀t≤r,subcounts Q z t=(((t:ℤ)+1)*x.b)/x.n)):=by
  let L:=x.m+x.n
  let k:=x.a+x.b
  have len:(L:ℤ)=(x.m:ℤ)+x.n:=by push_cast [L];rfl
  have big:2≤L:=by dsimp[L];have:=x.np;omega
  have det:k*(x.m:ℤ)+1=x.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -x.det
  obtain ⟨H,walk,same⟩:=legal_walk x irr legal
  refine ⟨H,walk,same,fun z=>?_,fun z cent=>?_⟩
  · obtain ⟨j,limit,hit⟩:=first_visit kp kl det walk z
    exact ⟨j,by exact_mod_cast limit,hit⟩
  · obtain ⟨r,kind,hit,first⟩:=exact_return_walk kp kl x.mp x.np len det walk z cent
    refine ⟨r,hit,first,?_⟩
    rcases kind with ⟨upper,rfl⟩|⟨lower,rfl⟩
    · refine Or.inl ⟨upper,rfl,fun t fit=>?_⟩
      have small:t<x.m+x.n:=by have:=x.np;omega
      rw [←same z t small,upper]
      have cut:=Christoffel.prefix_upper x.det (by exact_mod_cast x.mp) (by exact_mod_cast x.np) (h:=(t:ℤ)+1) (by positivity) (by omega)
      simpa only [profile,Christoffel.count,Nat.cast_add,add_mul,one_mul,add_comm (x.a+x.b) ((t:ℤ)*(x.a+x.b))] using cut
    · refine Or.inr ⟨lower,rfl,fun t fit=>?_⟩
      have small:t+1<x.m+x.n:=by omega
      have sameC:=((short_collision kp kl det (h:=k-1) (g:=k) (by dsimp[k];omega) (by dsimp[k] at *;omega) kp.le kl (by omega)).mpr ⟨rfl,rfl⟩) t (by positivity) (by dsimp[L];omega)
      rw [←same z t (by omega),lower]
      change profile k L (k-1) t=_
      rw [sameC]
      have cut:=Christoffel.prefix_lower x.det (by exact_mod_cast x.mp) (by exact_mod_cast x.np) (h:=(t:ℤ)+1) (by positivity) (by omega)
      simpa only [k,L,profile,Christoffel.count,Nat.cast_add,add_mul,one_mul,add_comm (x.a+x.b) ((t:ℤ)*(x.a+x.b))] using cut

#print axioms full_separation
#print axioms short_collision
#print axioms geometric_collision
#print axioms two_return_times
#print axioms legal_factor
#print axioms legal_walk
#print axioms first_visit
#print axioms exact_return_walk
#print axioms legal_return_coding
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

