import QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth

private theorem descend {p q:ℕ} (w:ℕ) (n i u v:ℕ) (sz:i<2^n) (up:0<u) (vp:0<v) (sum:u+v=w)
    (nu:p=(mesh n i).a*u+(mesh n i).c*v) (de:q=(mesh n i).b*u+(mesh n i).d*v):
    ∃ h j z:ℕ,j<2^h ∧ 0<z ∧ p=((mesh h j).a+(mesh h j).c)*z ∧ q=((mesh h j).b+(mesh h j).d)*z:=by
  induction w using Nat.strong_induction_on generalizing n i u v with
  | h w ih=>
    rcases lt_trichotomy u v with uv|eq|vu
    · let t:=v-u
      have val:u+t=v:=Nat.add_sub_of_le uv.le
      apply ih (u+t) (by omega) (n+1) (2*i+1) u t (by rw [pow_succ];omega) up (by omega) rfl
      · rw [mesh_right];dsimp only [Box.right];nlinarith only [nu,congrArg ((mesh n i).c*·) val]
      · rw [mesh_right];dsimp only [Box.right];nlinarith only [de,congrArg ((mesh n i).d*·) val]
    · subst v
      exact ⟨n,i,u,sz,up,by rw [Nat.add_mul,nu],by rw [Nat.add_mul,de]⟩
    · let t:=u-v
      have val:v+t=u:=Nat.add_sub_of_le vu.le
      apply ih (t+v) (by omega) (n+1) (2*i) t v (by rw [pow_succ];omega) (by omega) vp rfl
      · rw [mesh_left];dsimp only [Box.left];nlinarith only [nu,congrArg ((mesh n i).a*·) val]
      · rw [mesh_left];dsimp only [Box.left];nlinarith only [de,congrArg ((mesh n i).b*·) val]

theorem rational_birth {p q:ℕ} (pp:0<p) (pq:p<q):
    ∃ h j z:ℕ,j<2^h ∧ 0<z ∧ p=((mesh h j).a+(mesh h j).c)*z ∧ q=((mesh h j).b+(mesh h j).d)*z:=by
  apply descend q 0 0 (q-p) p (by decide) (by omega) pp (by omega)
  · change p=0*(q-p)+1*p;omega
  · change q=1*(q-p)+1*p;omega

#print axioms rational_birth
end MinkowskiSeparation.MixedGrowth

