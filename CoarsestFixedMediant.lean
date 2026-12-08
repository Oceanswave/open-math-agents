import MinimumHeightAudit
import TrappedSeedHull
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 Bisection Chords

theorem unique_mediant {a b c d p q:ℕ} (bp:0<b) (dp:0<d) (det:b*c=a*d+1)
    (lo:a*q<b*p) (hi:p*d<c*q) (eq:q=b+d):p=a+c:=by
  let v:=b*p-a*q
  let w:=c*q-p*d
  have V:a*q+v=b*p:=by dsimp[v];omega
  have W:p*d+w=c*q:=by dsimp[w];omega
  have vp:1≤v:=by omega
  have wp:1≤w:=by omega
  have mass:b*w+d*v=q:=by nlinarith only [congrArg (·*q) det,congrArg (·*d) V,congrArg (·*b) W]
  have v1:v=1:=by
    by_contra! bad
    have z:=Nat.mul_le_mul_left d (show 2≤v by omega)
    have z':=Nat.mul_le_mul_left b wp
    omega
  rw [v1,eq] at V
  apply Nat.eq_of_mul_eq_mul_left bp
  nlinarith only [V,det]

noncomputable def centralValue (n i:ℕ):ℝ:=point (n+1) (2*i+1)

theorem fixed_parent_bounds {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ}
    (wl:l∈Ioo (0:ℝ) 1) (wu:u∈Ioo (0:ℝ) 1) (fl:f l=l) (fu:f u=u)
    {n i:ℕ} (fit:i<2^n) (left:(i:ℝ)/2^n≤l) (right:u≤((i:ℝ)+1)/2^n):
    point n i≤l ∧ u≤point n (i+1):=by
  obtain ⟨va,fa⟩:=mesh_value hf fit.le
  obtain ⟨vc,fc⟩:=mesh_value hf (show i+1≤2^n from fit)
  have A:point n i≤l:=by
    by_contra! opp
    have z:=Orbit.increasing hf ⟨wl.1.le,wl.2.le⟩ va opp.le
    rw [fl,fa] at z
    have e:f l=(i:ℝ)/2^n:=fl.trans (le_antisymm z left)
    exact opp.ne (Orbit.dyadic_fiber hf ⟨wl.1.le,wl.2.le⟩ n i e)
  have C:u≤point n (i+1):=by
    by_contra! opp
    have z:=Orbit.increasing hf vc ⟨wu.1.le,wu.2.le⟩ opp.le
    rw [fu,fc] at z
    have e:f u=((i+1:ℕ):ℝ)/2^n:=fu.trans (le_antisymm (by simpa using right) z)
    exact opp.ne' (Orbit.dyadic_fiber hf ⟨wu.1.le,wu.2.le⟩ n (i+1) e)
  exact ⟨A,C⟩

theorem central_pair {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ}
    (wl:l∈Ioo (0:ℝ) 1) (wu:u∈Ioo (0:ℝ) 1) (fl:f l=l) (fu:f u=u)
    {n i:ℕ} (fit:i<2^n) (left:(i:ℝ)/2^n≤l) (right:u≤((i:ℝ)+1)/2^n)
    (mid:((2*i+1:ℕ):ℝ)/2^(n+1)∈Ioo l u):
    centralValue n i∈Ioo l u ∧ f (centralValue n i)=((2*i+1:ℕ):ℝ)/2^(n+1) ∧
    ∀p q:ℕ,0<q → (p:ℝ)/q∈Ioo l u →
      let v:=mesh n i;v.b+v.d≤q ∧ (q=v.b+v.d → p=v.a+v.c):=by
  have sz:2*i+1≤2^(n+1):=by rw [pow_succ];omega
  obtain ⟨vm,fm⟩:=mesh_value hf sz
  have lm:l<centralValue n i:=by
    by_contra! opp
    have z:=Orbit.increasing hf vm ⟨wl.1.le,wl.2.le⟩ opp
    rw [fl,fm] at z
    exact mid.1.not_ge z
  have mu:centralValue n i<u:=by
    by_contra! opp
    have z:=Orbit.increasing hf ⟨wu.1.le,wu.2.le⟩ vm opp
    rw [fu,fm] at z
    exact mid.2.not_ge z
  refine ⟨⟨lm,mu⟩,fm,?_⟩
  obtain ⟨A,C⟩:=fixed_parent_bounds hf wl wu fl fu fit left right
  intro p q qp between
  let v:=mesh n i
  have bp:0<v.b:=positive n i
  have dp:0<v.d:=positive n (i+1)
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have eq:=oriented n i fit
  have lo:v.a*q<v.b*p:=by
    have h:= (div_lt_div_iff₀ (by exact_mod_cast bp : 0<(v.b:ℝ)) Q).mp (A.trans_lt between.1)
    change (v.a:ℝ)*(q:ℝ)<(p:ℝ)*(v.b:ℝ) at h
    rw [mul_comm (p:ℝ)] at h
    exact_mod_cast h
  have hi:p*v.d<v.c*q:=by
    have h:=(div_lt_div_iff₀ Q (by exact_mod_cast dp : 0<(v.d:ℝ))).mp (between.2.trans_le C)
    exact_mod_cast h
  exact ⟨mediant_floor eq lo hi,unique_mediant bp dp eq lo hi⟩

#print axioms unique_mediant
#print axioms central_pair
end MinkowskiSeparation.MixedGrowth

