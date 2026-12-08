import FareyContactIsolation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

private theorem quotient_remainder {x z L r:ℤ} (lp:0 < L) (lo:0 ≤ r) (hi:r < L) (eq:x=z*L+r):x/L=z:=by
  apply (Int.ediv_eq_iff_of_pos lp).mpr
  constructor <;> nlinarith only [eq,lo,hi]

theorem full_profile {k L h:ℤ} (lp:0 < L) (hz:0 ≤ h) (hl:h < L):profile k L h L=k:=by
  exact quotient_remainder lp hz hl (by ring)

theorem central_final_profile {k L h:ℤ} (kp:0 < k) (kl:k < L) (tag:central k h):
    profile k L h (L-1)=(if h=k then k else k-1):=by
  rcases tag with rfl|rfl
  · rw [if_neg (show k-1≠k by omega)]
    exact quotient_remainder (kp.trans kl) (r:=L-1) (by omega) (by omega) (by ring)
  · rw [if_pos rfl]
    exact quotient_remainder (kp.trans kl) (r:=0) le_rfl (kp.trans kl) (by ring)

theorem mediant_window {k a m:ℤ} {L:ℕ} (large:2≤L) (kp:0 < k) (kl:k < (L:ℤ)) (det:k*m+1=a*L)
    {H:ℕ→ℤ} (walk:Walk k L H) {Q:ℕ→ℤ}
    (read_:∀p h:ℕ,h < L → profile k L (H p) h=subcounts Q p h) (p:ℕ):
    subcounts Q p L=k ∨ central k (H (p+1)) ∧
      subcounts Q p L=subcounts Q p 1+(if H (p+1)=k then k else k-1):=by
  have jo:=subcounts_join Q p 1 (L-1)
  rw [show 1+(L-1)=L by omega] at jo
  have back:=read_ (p+1) (L-1) (by omega)
  rw [Nat.cast_sub (by omega : 1≤L),Nat.cast_one] at back
  rcases continuation kp kl det walk p with eq|⟨_,tag⟩
  · left
    rw [←eq,shifted_profile (kp.trans kl),sub_add_cancel,full_profile (kp.trans kl) (walk p).1 (walk p).2.1] at back
    have one:=read_ p 1 (by omega)
    rw [Nat.cast_one] at one
    omega
  · exact Or.inr ⟨tag,by rw [←jo,←back,central_final_profile kp kl tag]⟩

theorem incoming_return_count {m n L:ℕ} (mp:0 < m) (np:0 < n) (len:L=m+n) {a b k:ℤ}
    (kp:0 < k) (kl:k < (L:ℤ)) (det:k*m+1=a*L) (dual:k*n=b*L+1)
    {Q:ℕ→ℤ} {H:ℕ→ℤ} (read_:∀p h:ℕ,h < L → profile k L (H p) h=subcounts Q p h)
    (p:ℕ) (tag:central k (H p)):
    let q:=if H p=k then m else n
    subcounts Q (p+(q-1)) 1=(if H p=k then 1 else 0):=by
  intro q
  have lp:=kp.trans kl
  rcases tag with lo|hi
  · have neq:H p≠k:=by omega
    change subcounts Q (p+((if H p=k then m else n)-1)) 1=_
    rw [if_neg neq,if_neg neq]
    have top:=read_ p n (by omega)
    have prev:=read_ p (n-1) (by omega)
    rw [lo] at top prev
    rw [Nat.cast_sub np,Nat.cast_one] at prev
    have t:profile k L (k-1) n=b:=quotient_remainder lp kp.le kl (by linear_combination dual)
    have s:profile k L (k-1) ((n:ℤ)-1)=b:=quotient_remainder lp (r:=0) le_rfl lp (by linear_combination dual)
    have jo:=subcounts_join Q p (n-1) 1
    rw [show n-1+1=n by omega] at jo
    omega
  · change subcounts Q (p+((if H p=k then m else n)-1)) 1=_
    rw [if_pos hi,if_pos hi]
    have top:=read_ p m (by omega)
    have prev:=read_ p (m-1) (by omega)
    rw [hi] at top prev
    rw [Nat.cast_sub mp,Nat.cast_one] at prev
    have t:profile k L k m=a:=quotient_remainder lp (r:=k-1) (by omega) (by omega) (by linear_combination det)
    have s:profile k L k ((m:ℤ)-1)=a-1:=quotient_remainder lp (r:=(L:ℤ)-1) (by omega) (by omega) (by linear_combination det)
    have jo:=subcounts_join Q p (m-1) 1
    rw [show m-1+1=m by omega] at jo
    omega

#print axioms mediant_window
#print axioms incoming_return_count
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

