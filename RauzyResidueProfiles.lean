import ChristoffelWords
import Mathlib.Data.Int.ModEq
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

def profile (k L h t:ℤ):ℤ:=(h+t*k)/L

def coincides (k L w h g:ℤ):Prop:=∀t:ℤ,0≤t → t≤w → profile k L h t=profile k L g t

private theorem same_residue {a b L:ℤ} (az:0≤a) (al:a<L) (bz:0≤b) (bl:b<L)
    (eq:a≡b [ZMOD L]):a=b:=by simpa only [Int.emod_eq_of_lt az al,Int.emod_eq_of_lt bz bl] using eq.eq

theorem inverse_step {k L m a:ℤ} (det:k*m+1=a*L):k*m≡-1 [ZMOD L]:=by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-a,by linear_combination -det⟩

theorem cancel_step {k L m a s t:ℤ} (det:k*m+1=a*L) (eq:s*k≡t*k [ZMOD L]):
    s≡t [ZMOD L]:=by
  have one:=inverse_step det
  have compare: s*(k*m)≡t*(k*m) [ZMOD L]:=by simpa only [mul_assoc] using eq.mul_right m
  have result:=((one.mul_left s).symm.trans compare).trans (one.mul_left t)
  simpa using result.neg

private theorem distinguishes {k L h g c t:ℤ} (lp:0<L) (hc:h<c) (cg:c≤g) (div:L∣c+t*k):
    profile k L h t<profile k L g t:=by
  obtain ⟨q,eq⟩:=div
  have left:h+t*k<q*L:=by linarith only [hc,eq,mul_comm q L]
  have right:q*L≤g+t*k:=by linarith only [cg,eq,mul_comm q L]
  exact lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul lp).mpr left) ((Int.le_ediv_iff_mul_le lp).mpr right)

private theorem adjacent_same {k L c t:ℤ} (lp:0<L) (miss:¬L∣c+t*k):
    profile k L (c-1) t=profile k L c t:=by
  let z:=c+t*k
  have rem:0<z%L:=lt_of_le_of_ne (Int.emod_nonneg _ lp.ne') (Ne.symm (fun eq=>miss (Int.dvd_of_emod_eq_zero eq)))
  have small:=Int.emod_lt_of_pos z lp
  have eq:z%L+L*(z/L)=z:=by linarith only [Int.mul_ediv_add_emod z L]
  change (c-1+t*k)/L=z/L
  rw [show c-1+t*k=(z%L-1)+L*(z/L) by dsimp [z] at *;linarith only [eq],Int.add_mul_ediv_left _ _ lp.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

private theorem cut_at {k L m a:ℤ} (det:k*m+1=a*L) (c:ℤ):
    L∣c+((c*m)%L)*k:=by
  have h:=((Int.mod_modEq (c*m) L).mul_right k).trans (show (c*m)*k≡-c [ZMOD L] by
    simpa only [mul_neg_one,show c*m*k=c*(k*m) by ring] using (inverse_step det).mul_left c)
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h.add_left c)

theorem full_separation {k L m a:ℤ} (lp:0<L) (det:k*m+1=a*L) {h g:ℤ}
    (hz:0≤h) (hl:h<L) (gz:0≤g) (gl:g<L):
    coincides k L (L-1) h g ↔ h=g:=by
  refine ⟨?_,fun eq _ _ _=>by rw [eq]⟩
  intro all_
  have one {u v:ℤ} (uv:u<v) (eq:coincides k L (L-1) u v):False:=by
    let t:=((u+1)*m)%L
    have h:=distinguishes (k:=k) (t:=t) lp (show u<u+1 by omega) (show u+1≤v by omega) (cut_at det (u+1))
    exact (ne_of_lt h) (eq t (Int.emod_nonneg _ lp.ne') (by have:=Int.emod_lt_of_pos ((u+1)*m) lp;dsimp[t];omega))
  rcases lt_trichotomy h g with ord|eq|ord
  · exact False.elim (one ord all_)
  · exact eq
  · exact False.elim (one ord (fun t z l=>(all_ t z l).symm))

theorem short_collision {k L m a:ℤ} (kp:0<k) (kl:k<L) (det:k*m+1=a*L) {h g:ℤ}
    (hz:0≤h) (hl:h<L) (gz:0≤g) (gl:g<L) (ord:h<g):
    coincides k L (L-2) h g ↔ h=k-1 ∧ g=k:=by
  have lp:0<L:=kp.trans kl
  constructor
  · intro eq
    have only (c:ℤ) (hc:h<c) (cg:c≤g):c=k:=by
      let t:=(c*m)%L
      have tz:0≤t:=Int.emod_nonneg _ lp.ne'
      have tl:t<L:=Int.emod_lt_of_pos _ lp
      have hit:L∣c+t*k:=cut_at det c
      have last:t=L-1:=by
        by_contra neq
        exact (ne_of_lt (distinguishes lp hc cg hit)) (eq t tz (by omega))
      obtain ⟨q,dq⟩:=hit
      rw [last] at dq
      have congr:c≡k [ZMOD L]:=Int.modEq_iff_dvd.mpr ⟨k-q,by linarith only [dq,show (L-1)*k=L*k-k by ring,show L*(k-q)=L*k-L*q by ring]⟩
      exact same_residue (by omega) (by omega) kp.le kl congr
    have one:=only (h+1) (by omega) (by omega)
    have two:=only g ord le_rfl
    omega
  · rintro ⟨he,ge⟩ t tz tl
    subst h;subst g
    apply adjacent_same lp
    intro hit
    have eq:t*k≡(-1)*k [ZMOD L]:=Int.modEq_iff_dvd.mpr (by
      obtain ⟨q,dq⟩:=hit;exact ⟨-q,by linear_combination -dq⟩)
    have root:=cancel_step det eq
    have last:(-1:ℤ)≡L-1 [ZMOD L]:=Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
    have bad:=same_residue tz (by omega) (by omega) (by omega) (root.trans last)
    omega

#print axioms full_separation
#print axioms short_collision
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

