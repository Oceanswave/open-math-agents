import RauzyResidueProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

def phase (k L h t:ℤ):ℤ:=(h+t*k)%L
def central (k h:ℤ):Prop:=h=k-1 ∨ h=k

theorem geometric_collision {k L m a h g:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L)
    (hz:0≤h) (hl:h<L) (gz:0≤g) (gl:g<L):
    coincides k L (L-2) h g ↔ h=g ∨ central k h ∧ central k g:=by
  rcases lt_trichotomy h g with ord|eq|ord
  · rw [short_collision kp kl det hz hl gz gl ord]
    unfold central;omega
  · subst g;simp [coincides]
  · have flip:coincides k L (L-2) h g ↔ coincides k L (L-2) g h:=
      ⟨fun e t z l=>(e t z l).symm,fun e t z l=>(e t z l).symm⟩
    rw [flip,short_collision kp kl det gz gl hz hl ord]
    unfold central;omega

theorem phase_eq {k L m a h t u:ℤ} (det:k*m+1=a*L):
    phase k L h t=phase k L h u ↔ t≡u [ZMOD L]:=by
  constructor
  · intro eq;exact cancel_step det (Int.ModEq.add_left_cancel' h eq)
  · intro eq;exact ((eq.mul_right k).add_left h).eq

theorem phase_chain (k L h t u:ℤ):phase k L (phase k L h t) u=phase k L h (t+u):=by
  unfold phase
  have eq:((h+t*k)%L+u*k)≡h+t*k+u*k [ZMOD L]:=(Int.mod_modEq _ _).add_right _
  simpa only [add_mul,add_assoc] using eq.eq

theorem two_return_times {k L m a:ℤ} (kp:0<k) (kl:k<L) (mp:0 < m) (ml:m < L) (det:k*m+1=a*L):
    (∀t:ℤ,0≤t → t<L → (central k (phase k L k t) ↔ t=0 ∨ t=m)) ∧
    (∀t:ℤ,0≤t → t<L → (central k (phase k L (k-1) t) ↔ t=0 ∨ t=L-m)):=by
  have lp:=kp.trans kl
  have kp0:0≤k-1:=by omega
  have kpl:k-1<L:=by omega
  have upper:phase k L k m=k-1:=by
    have e:=((inverse_step det).add_left k).eq
    change (k+m*k)%L=k-1
    rw [mul_comm m k,e,show k+ -1=k-1 by ring,Int.emod_eq_of_lt kp0 kpl]
  have lower:phase k L (k-1) (L-m)=k:=by
    have eq:(k-1+(L-m)*k)≡k [ZMOD L]:=by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨a-k,by linear_combination det⟩
    simpa only [phase,Int.emod_eq_of_lt kp.le kl] using eq.eq
  have first:phase k L k 0=k:=by simp [phase,Int.emod_eq_of_lt kp.le kl]
  have second:phase k L (k-1) 0=k-1:=by simp [phase,Int.emod_eq_of_lt kp0 kpl]
  have uniq {h t u:ℤ} (tz:0≤t) (tl:t<L) (uz:0≤u) (ul:u<L):
      phase k L h t=phase k L h u ↔ t=u:=by
    rw [phase_eq det]
    exact ⟨fun e=>by simpa only [Int.emod_eq_of_lt tz tl,Int.emod_eq_of_lt uz ul] using e.eq,fun e=>e ▸ Int.ModEq.refl _⟩
  constructor
  · intro t tz tl
    change (phase k L k t=k-1 ∨ phase k L k t=k) ↔ _
    have a1:phase k L k t=k-1 ↔ t=m:=by simpa only [upper] using uniq (h:=k) tz tl mp.le ml
    have a2:phase k L k t=k ↔ t=0:=by simpa only [first] using uniq (h:=k) tz tl (by omega : (0:ℤ)≤0) lp
    rw [a1,a2,or_comm]
  · intro t tz tl
    change (phase k L (k-1) t=k-1 ∨ phase k L (k-1) t=k) ↔ _
    have a1:phase k L (k-1) t=k-1 ↔ t=0:=by simpa only [second] using uniq (h:=k-1) tz tl (by omega : (0:ℤ)≤0) lp
    have a2:phase k L (k-1) t=k ↔ t=L-m:=by simpa only [lower] using uniq (h:=k-1) (u:=L-m) tz tl (by omega) (by omega)
    rw [a1,a2]

#print axioms geometric_collision
#print axioms phase_chain
#print axioms two_return_times
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

