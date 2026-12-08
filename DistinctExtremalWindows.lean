import TwoOccurrenceShadow
namespace MinkowskiSeparation.MixedGrowth
open Set OMA.S_oeis_a048820 Bisection Chords Chords.BirthFan

theorem reduced_overlap_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {u h L D:ℕ} (hp:0<h) (cap:u+h≤D) (big:12≤D) (late:16≤u+h+L)
    (eq:block (bit x) u L=block (bit x) (u+h) L):
    let K:=2^h-1;let p:=K*address x u+block (bit x) u h;let q:=2^u*K
    2^(u+h+L)*(p.gcd q)^2≤(ageFromBits D+4)*q^2:=by
  let K:=2^h-1
  let p:=K*address x u+block (bit x) u h
  let q:=2^u*K
  let g:=p.gcd q
  let a:=p/g
  let b:=q/g
  have pos:1<2^h:=Nat.one_lt_two_pow hp.ne'
  have qp:0<q:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp[K];omega)
  have gp:0<g:=Nat.gcd_pos_of_pos_right _ qp
  have A:a*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have B:b*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have bp:0<b:=by
    apply Nat.pos_of_ne_zero
    intro z
    exact qp.ne' (B.symm.trans (by rw [z,zero_mul]))
  have bq:b≤q:=B ▸ Nat.le_mul_of_pos_right _ gp
  have fits:q<2^(u+h):=by dsimp[q,K];rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  obtain ⟨lo,hi⟩:=overlap_fraction (show 0≤x by linarith [win.1]) u h L eq
  change address x (u+h+L)*q≤2^(u+h+L)*p at lo
  change 2^(u+h+L)*p≤(address x (u+h+L)+1)*q at hi
  rw [←A,←B,←Nat.mul_assoc,←Nat.mul_assoc] at lo hi
  have z:=address_rational_shadow hf win fx side bp late big (bq.trans_lt (fits.trans_le (Nat.pow_le_pow_right (by decide) cap)))
    ((mul_le_mul_iff_left₀ gp).mp lo) ((mul_le_mul_iff_left₀ gp).mp hi)
  change 2^(u+h+L)*g^2≤(ageFromBits D+4)*q^2
  rw [←B,mul_pow,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ z

theorem distinct_early_windows {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {D L:ℕ} (big:12≤D) (late:16≤L) (len:D+Nat.log 2 (ageFromBits D+4)<L):
    Function.Injective (fun i:Fin (D+1)=>block (bit x) i.val L):=by
  have diff (u v:ℕ) (uv:u<v) (vb:v≤D):block (bit x) u L≠block (bit x) v L:=by
    obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le uv.le
    intro eq
    have hp:0<h:=by omega
    obtain ⟨lo,hi⟩:=overlap_fraction (show 0≤x by linarith [win.1]) u h L eq
    have hp':1<2^h:=Nat.one_lt_two_pow hp.ne'
    let q:=2^u*(2^h-1)
    have qp:0<q:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have lt:q<2^(u+h):=by dsimp[q];rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    let A:=ageFromBits D+4
    have z:2^(u+h+L)≤A*q^2:=address_rational_shadow hf win fx side qp (by omega) big (lt.trans_le (Nat.pow_le_pow_right (by decide) vb)) lo hi
    have pow_:2^(u+h)*2^L≤2^(u+h)*(A*2^(u+h)):=by
      rw [←pow_add];apply z.trans
      simpa only [pow_two,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using Nat.mul_le_mul_left A (Nat.pow_le_pow_left lt.le 2)
    have short:=Nat.le_of_mul_le_mul_left pow_ (Nat.two_pow_pos (u+h))
    have cap:A<2^(Nat.log 2 A+1):=Nat.lt_pow_succ_log_self (by decide) _
    have strict:2^L<2^(Nat.log 2 A+1+(u+h)):=by
      rw [pow_add];exact short.trans_lt (Nat.mul_lt_mul_of_pos_right cap (Nat.two_pow_pos _))
    have hit: L<Nat.log 2 A+1+(u+h):=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict
    change D+Nat.log 2 A<L at len
    omega
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with l|e|r
  · exact (diff _ _ l (by have z:=j.isLt;omega) eq).elim
  · exact e
  · exact (diff _ _ r (by have z:=i.isLt;omega) eq.symm).elim

#print axioms reduced_overlap_height
#print axioms distinct_early_windows
end MinkowskiSeparation.MixedGrowth

