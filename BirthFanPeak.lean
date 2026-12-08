import CriticalFanIndex
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

noncomputable def gap (q d M t:ℕ):ℝ:=1/((q:ℝ)*(d+t*q))-1/((M:ℝ)*2^t)
def stopping (q d M t:ℕ):Prop:=(d+t*q)*(d+(t+1)*q)≤M*2^(t+1)
instance (q d M t:ℕ):Decidable (stopping q d M t):=by unfold stopping;infer_instance

theorem decrease {q d M:ℕ} (qp:0<q) (dp:0<d) (mp:0<M) (t:ℕ):
    gap q d M (t+1)≤gap q d M t ↔ stopping q d M t := by
  let Q:ℝ:=q
  let D:ℝ:=(d:ℝ)+t*q
  let S:ℝ:=(M:ℝ)*2^t
  have Qp:0<Q:=by dsimp [Q];exact_mod_cast qp
  have Dp:0<D:=by dsimp [D];positivity
  have Sp:0<S:=by dsimp [S];positivity
  have nextD:(d:ℝ)+(t+1:ℕ)*q=D+Q:=by dsimp [D,Q];push_cast;ring
  have nextS:(M:ℝ)*2^(t+1)=2*S:=by dsimp [S];rw [pow_succ];ring
  have eq:1/(Q*D)-1/S-(1/(Q*(D+Q))-1/(2*S))=(2*S-D*(D+Q))/(2*S*D*(D+Q)):=by
    field_simp [Qp.ne',Dp.ne',Sp.ne',(add_pos Dp Qp).ne'];ring
  unfold gap
  rw [nextD,nextS]
  change 1/(Q*(D+Q))-1/(2*S)≤1/(Q*D)-1/S ↔ _
  rw [←sub_nonneg,eq,le_div_iff₀ (by positivity),zero_mul,sub_nonneg]
  unfold stopping
  dsimp [S]
  rw [←nextD,←nextS]
  dsimp [D]
  exact_mod_cast Iff.rfl

theorem later {q d M t:ℕ} (pos:2≤t) (s:stopping q d M t):stopping q d M (t+1):=by
  have h:=Nat.mul_le_mul_right q pos
  have le:d+(t+1+1)*q≤2*(d+t*q):=by nlinarith only [h,Nat.zero_le d]
  have prod:=Nat.mul_le_mul_left (d+(t+1)*q) le
  unfold stopping at *
  rw [pow_succ 2 (t+1)]
  nlinarith only [prod,s]

theorem cap_power (n:ℕ): (4*n+43)^2≤2^(2*n+13) := by
  induction n with
  | zero=>decide
  | succ n ih=>
    have h:=Nat.pow_le_pow_left (show 4*(n+1)+43≤2*(4*n+43) by omega) 2
    rw [show 2*(n+1)+13=(2*n+13)+2 by omega,pow_add]
    norm_num
    nlinarith only [h,ih]

theorem has_stop {q d M:ℕ} (dq:d≤q) (mp:0<M) :
    ∃ k:ℕ,stopping q d M (2+k) := by
  let l:=Nat.log 2 q
  let t:=4*l+40
  have qbound:q≤2^(l+1):=(Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
  have d1:d+t*q≤(4*l+43)*2^(l+1):=by
    apply le_trans _ (Nat.mul_le_mul_left _ qbound)
    dsimp only [t];nlinarith only [dq,Nat.zero_le q]
  have d2:d+(t+1)*q≤(4*l+43)*2^(l+1):=by
    apply le_trans _ (Nat.mul_le_mul_left _ qbound)
    dsimp only [t];nlinarith only [dq,Nat.zero_le q]
  have pair:=Nat.mul_le_mul d1 d2
  have k:((4*l+43)*2^(l+1))*((4*l+43)*2^(l+1))=(4*l+43)^2*2^(2*(l+1)):=by
    rw [show 2*(l+1)=(l+1)+(l+1) by omega,pow_add];ring
  rw [k] at pair
  have h:=Nat.mul_le_mul_right (2^(2*(l+1))) (cap_power l)
  rw [←pow_add] at h
  have pow:(2:ℕ)^(2*l+13+2*(l+1))≤2^(t+1):=Nat.pow_le_pow_right (by decide) (by dsimp [t];omega)
  have one:1≤M:=mp
  have mul:2^(t+1)≤M*2^(t+1):=by simpa only [one_mul] using Nat.mul_le_mul_right (2^(t+1)) one
  exact ⟨t-2,by unfold stopping;rw [show 2+(t-2)=t by dsimp[t];omega];exact pair.trans (h.trans (pow.trans mul))⟩

noncomputable def peak (q d M:ℕ) (dq:d≤q) (mp:0<M):ℕ:=2+Nat.find (has_stop dq mp)

theorem peak_spec {q d M:ℕ} (dq:d≤q) (mp:0<M):
    let p:=peak q d M dq mp
    2≤p ∧ stopping q d M p ∧ ∀ t:ℕ,2≤t → t<p → ¬stopping q d M t:=by
  let H:=has_stop dq mp
  refine ⟨by unfold peak;omega,Nat.find_spec H,?_⟩
  intro t ht lt
  have z:=Nat.find_min H (m:=t-2) (by change t<2+Nat.find H at lt;omega)
  rwa [show 2+(t-2)=t by omega] at z

theorem peak_bounds_late {q d M:ℕ} (qp:0<q) (dp:0<d) (mp:0<M) (dq:d≤q)
    {t:ℕ} (ht:2≤t): gap q d M t≤gap q d M (peak q d M dq mp) := by
  let p:=peak q d M dq mp
  obtain ⟨p2,stop,first⟩:=peak_spec dq mp
  by_cases le:t≤p
  · have up (u:ℕ) (tu:t≤u) (up_:u≤p):gap q d M t≤gap q d M u:=by
      induction u,tu using Nat.le_induction with
      | base=>rfl
      | succ z tz ih=>
        exact (ih (by omega)).trans (le_of_lt (lt_of_not_ge (fun g=>first z (by omega) (by omega) ((decrease qp dp mp z).mp g))))
    exact up p le le_rfl
  · have down (u:ℕ) (pu:p≤u):stopping q d M u ∧ gap q d M u≤gap q d M p:=by
      induction u,pu using Nat.le_induction with
      | base=>exact ⟨stop,le_rfl⟩
      | succ z pz ih=>exact ⟨later (by omega) ih.1,((decrease qp dp mp z).mpr ih.1).trans ih.2⟩
    exact (down t (by omega)).2

theorem peak_or_birth {q d M:ℕ} (qp:0<q) (dp:0<d) (mp:0<M) (dq:d≤q) (t:ℕ):
    gap q d M t≤gap q d M 0 ∨ gap q d M t≤gap q d M (peak q d M dq mp) := by
  by_cases late:2≤t
  · exact Or.inr (peak_bounds_late qp dp mp dq late)
  interval_cases t
  · exact Or.inl le_rfl
  · by_cases first:stopping q d M 0
    · exact Or.inl ((decrease qp dp mp 0).mpr first)
    · have second:¬stopping q d M 1:=by
        unfold stopping at first ⊢
        norm_num at first ⊢
        nlinarith only [Nat.mul_le_mul_left (d+q) dq,first,Nat.zero_le ((d+q)*q)]
      exact Or.inr ((le_of_lt (lt_of_not_ge (fun h=>second ((decrease qp dp mp 1).mp h)))).trans (peak_bounds_late qp dp mp dq (t:=2) le_rfl))

#print axioms peak_or_birth
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

