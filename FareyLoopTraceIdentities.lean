import ReturnWordTraceBridge
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump

theorem profile_prefix_eq {k a h g:ℤ} {L m d:ℕ}
    (agree:∀t:ℕ,t≤d → profile k L h t=profile a m g t):
    profileWord k L h d=profileWord a m g d:=by
  apply List.ext_getElem
  · simp [profileWord]
  · intro i hi _
    have il:i<d:=by simpa [profileWord] using hi
    simp only [profileWord,List.getElem_ofFn,profileDigit]
    have next:=agree (i+1) (by omega)
    push_cast at next
    rw [next,agree i il.le]

theorem loop_trace_identities {α:ℝ} (v:FareyBracket α)
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m+v.n:ℕ)) (mh:2≤v.m):
    let k:=v.a+v.b;let L:=v.m+v.n
    let U:=matrixWord (profileWord k L k v.m)
    let D:=matrixWord (profileWord k L (k-1) v.n)
    trace U=trace (matrixWord (word v.a v.m)) ∧
    trace D=trace (matrixWord (word v.b v.n)) ∧
    trace (U.merge D)=trace (matrixWord (word k L)) ∧
    trace (D.merge U)=trace (matrixWord (word k L)):=by
  intro k L U D
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  have mp:(0:ℤ)<v.m:=by exact_mod_cast v.mp
  have np:(0:ℤ)<v.n:=by exact_mod_cast v.np
  have LL:0<L:=by dsimp[L];omega
  have up:profileWord k L k v.m=profileWord v.a v.m (v.a-1) v.m:=by
    apply profile_prefix_eq
    intro t ht
    have cut:=prefix_upper v.det mp np (h:=(t:ℤ)+1) (by positivity) (by omega)
    change (k+(t:ℤ)*k)/(L:ℤ)=((v.a-1)+(t:ℤ)*v.a)/v.m
    rw [show k+(t:ℤ)*k=((t:ℤ)+1)*k by ring,show v.a-1+(t:ℤ)*v.a=((t:ℤ)+1)*v.a-1 by ring,len]
    exact cut
  have down:profileWord k L (k-1) v.n=profileWord v.b v.n v.b v.n:=by
    apply profile_prefix_eq
    intro t ht
    have copy:=((short_collision kp kl det (h:=k-1) (g:=k) (by omega) (by omega) kp.le kl (by omega)).mpr ⟨rfl,rfl⟩) t (by positivity) (by dsimp [L];omega)
    rw [copy]
    have cut:=prefix_lower v.det mp np (h:=(t:ℤ)+1) (by positivity) (by omega)
    change (k+(t:ℤ)*k)/(L:ℤ)=(v.b+(t:ℤ)*v.b)/v.n
    rw [show k+(t:ℤ)*k=((t:ℤ)+1)*k by ring,show v.b+(t:ℤ)*v.b=((t:ℤ)+1)*v.b by ring,len]
    exact cut
  have phaseU:v.a-1≡(1-(v.n:ℤ))*v.a [ZMOD (v.m:ℤ)]:=Int.modEq_iff_dvd.mpr ⟨-v.b,by linear_combination -v.det⟩
  have join:k-1≡k+(v.m:ℤ)*k [ZMOD (L:ℤ)]:=Int.modEq_iff_dvd.mpr ⟨v.a,by linear_combination det⟩
  have mixed:trace (U.merge D)=trace (matrixWord (word k L)):=by
    dsimp only [U,D]
    rw [←append_matrix,←profile_join LL join]
    exact profile_full_trace LL (r:=1) (by simp)
  refine ⟨?_,?_,mixed,(trace_conjugate D U).trans mixed⟩
  · dsimp only [U];rw [up];exact profile_full_trace v.mp phaseU
  · dsimp only [D];rw [down];exact profile_full_trace v.np (r:=1) (by simp)

theorem legal_loop_matrices {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool}
    (legal:shortCounts α (zeroPrefix s) (v.m+v.n)) (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m+v.n:ℕ)) (mh:2≤v.m):
    let k:=v.a+v.b;let L:=v.m+v.n
    let U:=matrixWord (profileWord k L k v.m);let D:=matrixWord (profileWord k L (k-1) v.n)
    ∃H:ℕ→ℤ,Walk k L H ∧
      (∀b,H b=k → digitsMatrix s b v.m=U) ∧ (∀b,H b=k-1 → digitsMatrix s b v.n=D) ∧
      trace U=trace (matrixWord (word v.a v.m)) ∧ trace D=trace (matrixWord (word v.b v.n)) ∧
      trace (U.merge D)=trace (matrixWord (word k L)) ∧ trace (D.merge U)=trace (matrixWord (word k L)):=by
  intro k L U D
  obtain ⟨H,walk,read_⟩:=legal_walk v irr legal
  refine ⟨H,walk,?_,?_,loop_trace_identities v kp kl mh⟩
  · intro b tag
    apply actual_profile_matrix
    intro t ht
    have eq:=read_ b t (by have:=v.np;omega)
    rw [tag] at eq
    exact eq.symm
  · intro b tag
    apply actual_profile_matrix
    intro t ht
    have eq:=read_ b t (by omega)
    rw [tag] at eq
    exact eq.symm

#print axioms loop_trace_identities
#print axioms legal_loop_matrices
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

