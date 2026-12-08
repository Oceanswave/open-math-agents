import SimultaneousSplitMinima
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 Bisection Chords Chords.BirthFan

def splitCandidate (n i:ℕ):Prop:=
  let v:=mesh n i;let M:=2^n;let j:=2*i+1;let p:=v.a+v.c;let q:=v.b+v.d
  i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*v.a<j*v.b ∧ j*v.d<2*M*v.c ∧
    splitClear n i p q (max 12 (Nat.log 2 q+1))
def splitBand (n i:ℕ):Set ℝ:=
  Set.Icc (max (5/12) (max ((i:ℝ)/2^n) (point n i)))
    (min (3/7) (min (((i:ℝ)+1)/2^n) (point n (i+1))))

theorem split_orbit_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ}
    (wl:l∈Ioo (5/12:ℝ) (3/7)) (wu:u∈Ioo (5/12:ℝ) (3/7)) (fl:f l=l) (fu:f u=u)
    (sl:Separated l) (su:Separated u) (lu:l<u):
    ∃ n i:ℕ,splitCandidate n i ∧ ∀k:ℕ,(f^[k]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈splitBand n i:=by
  have L:l∈Ioo (0:ℝ) 1:=⟨by linarith [wl.1],by linarith [wl.2]⟩
  have U:u∈Ioo (0:ℝ) 1:=⟨by linarith [wu.1],by linarith [wu.2]⟩
  obtain ⟨n,i,fit,left,right,mid⟩:=coarsest_split L.1 U.2 lu
  obtain ⟨A,C⟩:=fixed_parent_bounds hf L U fl fu fit left right
  obtain ⟨central,img,_⟩:=central_pair hf L U fl fu fit left right mid
  let v:=mesh n i;let p:=v.a+v.c;let q:=v.b+v.d
  have bp:0<v.b:=positive n i
  have dp:0<v.d:=positive n (i+1)
  have qp:0<q:=add_pos bp dp
  have B:0<(v.b:ℝ):=by exact_mod_cast bp
  have D:0<(v.d:ℝ):=by exact_mod_cast dp
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have val:centralValue n i=(p:ℝ)/q:=by simpa only [p,q,v,Nat.cast_add] using central_is_mediant n i
  rw [val] at central
  have seed:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7):=⟨wl.1.trans central.1,central.2.trans wu.2⟩
  have cap:q<2^(max 12 (Nat.log 2 q+1)):=(Nat.lt_pow_succ_log_self (by decide : 1<2) q).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have zmem:((2*i+1:ℕ):ℝ)/2^(n+1)∈Icc (0:ℝ) 1:=⟨(L.1.trans mid.1).le,(mid.2.trans U.2).le⟩
  refine ⟨n,i,⟨fit,?_,?_,?_,?_,split_margins sl su qp (le_max_left ..) cap seed left right central⟩,?_⟩
  · have h:=(lt_div_iff₀ Q).mp seed.1
    exact_mod_cast (by linarith only [h] : (5:ℝ)*q<12*p)
  · have h:=(div_lt_iff₀ Q).mp seed.2
    exact_mod_cast (by linarith only [h] : (7:ℝ)*p<3*q)
  · have h:=(div_lt_div_iff₀ B (by positivity : 0<(2:ℝ)^(n+1))).mp (A.trans_lt mid.1)
    change (v.a:ℝ)*2^(n+1)<((2*i+1:ℕ):ℝ)*v.b at h
    rw [pow_succ] at h
    exact_mod_cast (by linarith only [h] : (2:ℝ)*2^n*v.a<((2*i+1:ℕ):ℝ)*v.b)
  · have h:=(div_lt_div_iff₀ (by positivity : 0<(2:ℝ)^(n+1)) D).mp (mid.2.trans_le C)
    change ((2*i+1:ℕ):ℝ)*v.d<(v.c:ℝ)*2^(n+1) at h
    rw [pow_succ] at h
    exact_mod_cast (by linarith only [h] : ((2*i+1:ℕ):ℝ)*v.d<(2:ℝ)*2^n*v.c)
  · intro k
    have lbound:=ordered_iterate hf ⟨L.1.le,L.2.le⟩ zmem mid.1.le k
    have ubound:=ordered_iterate hf zmem ⟨U.1.le,U.2.le⟩ mid.2.le k
    rw [fixed_iterate fl] at lbound
    rw [fixed_iterate fu] at ubound
    exact ⟨max_le (wl.1.le.trans lbound) (max_le (left.trans lbound) (A.trans lbound)),
      le_min (ubound.trans wu.2.le) (le_min (ubound.trans right) (ubound.trans C))⟩

#print axioms split_orbit_witness
end MinkowskiSeparation.MixedGrowth

