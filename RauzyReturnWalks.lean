import RauzyLegalWalk
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

private theorem forced_until {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) {b u:ℕ}
    (away:∀j:ℕ,0<j → j≤u → ¬central k (phase k L (H b) j)):
    H (b+u)=phase k L (H b) u:=by
  induction u with
  | zero=>simp [phase,Int.emod_eq_of_lt (walk b).1 (walk b).2.1]
  | succ u ih=>
    have previous:=ih (fun j jp ju=>away j jp (by omega))
    have step:=continuation kp kl det walk (b+u)
    rw [previous,phase_chain] at step
    have neq:=away (u+1) (by omega) le_rfl
    push_cast at neq ⊢
    rw [Nat.add_assoc] at step
    exact step.elim Eq.symm (fun both=>False.elim (neq both.1))

theorem first_visit {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) (b:ℕ):
    ∃j:ℕ,(j:ℤ)<L ∧ central k (H (b+j)):=by
  let h:=H b
  let t:=((h-k)*m)%L
  have lp:=kp.trans kl
  have tz:0≤t:=Int.emod_nonneg _ lp.ne'
  have tl:t<L:=Int.emod_lt_of_pos _ lp
  have eq:phase k L h t=k:=by
    have e:L∣(h-k)+t*k:=by
      apply Int.modEq_zero_iff_dvd.mp
      have mod:=(((Int.mod_modEq ((h-k)*m) L).mul_right k).trans (show ((h-k)*m)*k≡-(h-k) [ZMOD L] by
        simpa only [mul_neg_one,show (h-k)*m*k=(h-k)*(k*m) by ring] using (inverse_step det).mul_left (h-k))).add_left (h-k)
      simpa only [add_neg_cancel] using mod
    have same:h+t*k≡k [ZMOD L]:=Int.modEq_iff_dvd.mpr (by obtain ⟨q,e⟩:=e;exact ⟨-q,by linear_combination -e⟩)
    simpa only [phase,Int.emod_eq_of_lt kp.le kl] using same.eq
  by_contra! none
  have track (i:ℕ) (il:(i:ℤ)<L):H (b+i)=phase k L h i:=by
    induction i with
    | zero=>simp [phase,h,Int.emod_eq_of_lt (walk b).1 (walk b).2.1]
    | succ i ih=>
      have step:=continuation kp kl det walk (b+i)
      rw [ih (by omega),phase_chain,Nat.add_assoc] at step
      exact step.elim Eq.symm (fun both=>False.elim (none (i+1) il both.2))
  have val:(t.toNat:ℤ)=t:=Int.toNat_of_nonneg tz
  have inside:(t.toNat:ℤ)<L:=val ▸ tl
  have at_:=track t.toNat inside
  rw [val,eq] at at_
  exact none _ inside (Or.inr at_)

private theorem next_visit {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) {b r:ℕ} (rp:0<r)
    (path:∀j:ℕ,0<j → j<r → ¬central k (phase k L (H b) j))
    (end_:central k (phase k L (H b) r)):
    central k (H (b+r)) ∧ ∀j:ℕ,0<j → j<r → ¬central k (H (b+j)):=by
  refine ⟨?_,fun j jp jr=>?_⟩
  · obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero rp.ne'
    have prev:=forced_until kp kl det walk (b:=b) (u:=u) (fun j jp ju=>path j jp (by omega))
    have step:=continuation kp kl det walk (b+u)
    rw [prev,phase_chain,Nat.add_assoc] at step
    push_cast at end_
    exact step.elim (fun eq=>eq ▸ end_) And.right
  · rw [forced_until kp kl det walk (b:=b) (u:=j) (fun i ip ij=>path i ip (by omega))]
    exact path j jp jr

theorem exact_return_walk {k L a:ℤ} {m n:ℕ} (kp:0<k) (kl:k<L) (mp:0 < m) (np:0 < n)
    (len:L=(m:ℤ)+n) (det:k*(m:ℤ)+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) (b:ℕ) (start:central k (H b)):
    ∃r:ℕ,(H b=k ∧ r=m ∨ H b=k-1 ∧ r=n) ∧ central k (H (b+r)) ∧
      ∀j:ℕ,0<j → j<r → ¬central k (H (b+j)):=by
  obtain ⟨left,right⟩:=two_return_times kp kl (by exact_mod_cast mp) (by omega) det
  rcases start with at_|at_
  · refine ⟨n,Or.inr ⟨at_,rfl⟩,next_visit kp kl det walk np ?_ ?_⟩
    · intro j jp jl
      rw [at_,right j (by positivity) (by omega)]
      omega
    · rw [at_,right n (by positivity) (by omega)]
      omega
  · refine ⟨m,Or.inl ⟨at_,rfl⟩,next_visit kp kl det walk mp ?_ ?_⟩
    · intro j jp jl
      rw [at_,left j (by positivity) (by omega)]
      omega
    · rw [at_,left m (by positivity) (by omega)]
      omega

#print axioms first_visit
#print axioms exact_return_walk
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

