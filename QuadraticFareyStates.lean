import QuadraticFareyInterval
open private CapturedTuple.bounds from CapturedTuple
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.Quadratic
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def State (q Q:Form) (f:ℝ→ℝ) (x:ℝ) (n j:ℕ) (t:ℝ) :=
  disc Q=disc q ∧ Q.l*Q.r<0 ∧ t∈Ioo (0:ℝ) 1 ∧ valR Q 1 (t/(1-t))=0 ∧ (2:ℝ)^n*f x=j+f t

theorem finite_states {q:Form} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (irr:Irrational x) (lead:q.l≠0) (fx:valR q x 1=0) :
    ∃ N:ℕ,∀ n:ℕ,N≤n → ∃ Q j t,State q Q f x n j t:=by
  obtain ⟨y,yx,factorisation⟩:=conjugate_root irr lead fx
  let eps:=|x-y|
  have ep : 0<eps:=abs_pos.mpr (sub_ne_zero.mpr yx.symm)
  obtain ⟨N,big⟩:=exists_nat_gt (1/eps)
  refine ⟨N,?_⟩
  intro n hn
  have nn : (N:ℝ)≤n:=by exact_mod_cast hn
  have bound : 1/((n:ℝ)+1)<eps:=by
    apply (div_lt_iff₀ (by positivity)).mpr
    have a:=(div_lt_iff₀ ep).mp big
    nlinarith only [a,mul_le_mul_of_nonneg_right nn ep.le,ep]
  obtain ⟨j,hj,enc⟩:=cover hf hx n
  have lr:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,t,ht,bal,ev⟩:=enc
  let s:=mesh n j
  change (1-t)*((s.a:ℝ)-x*s.b)+t*((s.c:ℝ)-x*s.d)=0 at bal
  change (2:ℝ)^n*f x=j+f t at ev
  have bp : 0<s.b:=positive n j
  have dp : 0<s.d:=positive n (j+1)
  have b : 0<(s.b:ℝ):=by exact_mod_cast bp
  have d : 0<(s.d:ℝ):=by exact_mod_cast dp
  have rat (a b:ℕ) : x≠(a:ℝ)/b:=by simpa only [Int.cast_natCast] using irr.ne_rational (a:ℤ) (b:ℤ)
  have lx : (s.a:ℝ)/s.b<x:=lt_of_le_of_ne ((div_le_iff₀ b).mpr lr.1) (rat s.a s.b).symm
  have xr : x<(s.c:ℝ)/s.d:=lt_of_le_of_ne ((le_div_iff₀ d).mpr lr.2) (rat s.c s.d)
  have tl : 0<t:=by
    by_contra! bad
    have e:t=0:=le_antisymm bad ht.1
    rw [e] at bal
    simp only [sub_zero,one_mul,zero_mul,add_zero] at bal
    have :=(div_lt_iff₀ b).mp lx;linarith
  have tr : t<1:=by
    by_contra! bad
    have e:t=1:=le_antisymm ht.2 bad
    rw [e] at bal
    simp only [sub_self,zero_mul,one_mul,zero_add] at bal
    have :=(lt_div_iff₀ d).mp xr;linarith
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n j hj
  have short : (s.c:ℝ)/s.d-(s.a:ℝ)/s.b<eps:=width.trans_lt bound
  exact ⟨pull q s,j,t,pull_disc (oriented n j hj),sign_at_cell lead bp dp yx factorisation lx xr short,
    ⟨tl,tr⟩,tail_root fx ⟨tl,tr⟩ bal,ev⟩
#print axioms finite_states
end MinkowskiSeparation.Quadratic
