import RauzyResidueProfiles
import ForcedPalindromeContext
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

private theorem lattice_window {k L:ℤ} (lp:0<L) {P:ℕ→ℤ} {w:ℕ} (start:P 0=0)
    (spread:∀ i≤w,∀ j≤w,(L*P i-i*k)-(L*P j-j*k)<L):
    ∃h:ℤ,0≤h ∧ h<L ∧ ∀t≤w,profile k L h t=P t:=by
  let S:=Finset.range (w+1)
  let D:=fun t:ℕ=>L*P t-(t:ℤ)*k
  have mem (t:ℕ):t∈S ↔ t≤w:=by simp [S,Nat.lt_succ_iff]
  have zero:0∈S:=(mem 0).mpr (by omega)
  obtain ⟨u,hu,top⟩:=S.exists_max_image D ⟨0,zero⟩
  have d0:D 0=0:=by simp [D,start]
  have pos:0≤D u:=by simpa only [d0] using top 0 zero
  have small:D u<L:=by
    have e:=spread u ((mem u).mp hu) 0 (by omega)
    simpa only [start,mul_zero,Nat.cast_zero,zero_mul,sub_self,sub_zero] using e
  refine ⟨D u,pos,small,?_⟩
  intro t ht
  have lower:=top t ((mem t).mpr ht)
  have upper:=spread u ((mem u).mp hu) t ht
  unfold profile
  apply (Int.ediv_eq_iff_of_pos lp).mpr
  dsimp [D] at *
  constructor <;> linarith only [lower,upper,mul_comm L (P t)]

private theorem positive_remainder {k L m a:ℤ} (lp:0<L) (det:k*m+1=a*L) {h:ℤ} (hp:0<h) (hl:h<L):
    0<(h*k)%L:=by
  apply lt_of_le_of_ne (Int.emod_nonneg _ lp.ne')
  intro eq
  have congr:h*k≡0*k [ZMOD L]:=by
    change (h*k)%L=(0*k)%L
    simpa only [zero_mul,Int.zero_emod] using eq.symm
  have e:=(cancel_step det congr).eq
  rw [Int.emod_eq_of_lt hp.le hl,Int.zero_emod] at e
  omega

theorem legal_factor {α:ℝ} (x:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} (legal:shortCounts α Q (x.m+x.n))
    (b w:ℕ) (wl:w<x.m+x.n):
    ∃h:ℤ,0≤h ∧ h<(x.m+x.n:ℕ) ∧ ∀t≤w,profile (x.a+x.b) (x.m+x.n:ℕ) h t=subcounts Q b t:=by
  let L:ℤ:=(x.m:ℤ)+x.n
  let k:=x.a+x.b
  have lp:0<L:=by dsimp[L];have:=x.mp;omega
  have det:k*(x.m:ℤ)+1=x.a*L:=by dsimp [k,L];linear_combination -x.det
  let P:=subcounts Q b
  let D:=fun h:ℕ=>L*P h-(h:ℤ)*k
  have z:P 0=0:=by simp [P,subcounts]
  have tight (i j:ℕ) (ij:i<j) (jw:j≤w): -L<D j-D i ∧ D j-D i<L:=by
    let t:=j-i
    have tp:0<t:=by dsimp[t];omega
    have short:t<x.m+x.n:=by dsimp[t];omega
    have T:0<(t:ℤ):=by exact_mod_cast tp
    have tl:(t:ℤ)<L:=by dsimp [L];exact_mod_cast short
    have rem:=positive_remainder lp det T tl
    have lim:=Int.emod_lt_of_pos ((t:ℤ)*k) lp
    have decomp:=Int.mul_ediv_add_emod ((t:ℤ)*k) L
    obtain ⟨low,high⟩:=legal (b+i) t tp short
    have floor:⌊(t:ℝ)*α⌋=(t:ℤ)*k/L:=by
      simpa [k,L,Christoffel.count] using Christoffel.irrational_cut (α:=α) x.det (by exact_mod_cast x.mp) (by exact_mod_cast x.np)
        (by simpa using (sub_pos.mp x.up)) (by simpa using (sub_pos.mp x.down)) T tl
    rw [FareyBracket.ceil_floor_gap irr tp,floor] at high
    rw [floor] at low
    have add:=subcounts_join Q b i t
    have sum:i+t=j:=by dsimp[t];omega
    rw [sum] at add
    have cast:(i:ℤ)+t=j:=by exact_mod_cast sum
    have lo:=mul_le_mul_of_nonneg_left low lp.le
    have hi:=mul_le_mul_of_nonneg_left high lp.le
    dsimp only [D,P]
    constructor <;> nlinarith only [rem,lim,decomp,lo,hi,congrArg (fun v:ℤ=>L*v) add,congrArg (fun v:ℤ=>v*k) cast]
  have span (i:ℕ) (iw:i≤w) (j:ℕ) (jw:j≤w):D i-D j<L:=by
    rcases lt_trichotomy i j with a|a|a
    · linarith only [(tight i j a jw).1]
    · simp [a,lp]
    · exact (tight j i a iw).2
  simpa only [Nat.cast_add,L,k] using lattice_window (k:=k) lp z span

#print axioms legal_factor
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

