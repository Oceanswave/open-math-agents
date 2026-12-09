import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib
/-! Every rational point with nonzero ordinate on these even twists has infinite order. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CongruentCurve
open Set

def abscissae (N:ℚ):Set ℚ:={x|∃y:ℚ,y^2=x*(x^2-N^2)}
def squareAbscissae (N:ℚ):Set ℚ:={x|0<x ∧ (∃t:ℚ,x=t^2) ∧ x∈abscissae N}

theorem triangle_square {a b k N:ℚ} (kp:0<k) (py:a^2+b^2=k^2) (area:a*b=2*N):
    (k/2)^2∈squareAbscissae N:=by
  refine ⟨sq_pos_of_pos (by positivity),⟨_,rfl⟩,(k*(a^2-b^2)/8),?_⟩
  have four:(a*b)^2=(2*N)^2:=congrArg (fun t:ℚ=>t^2) area
  linear_combination (norm:=ring_nf) (k^2/64)*(a^2+b^2+k^2)*py-(k^2/16)*four

theorem double_formula {x y N:ℚ} (curve:y^2=x*(x^2-N^2)) (yz:y≠0):
    ((x^2+N^2)/(2*y))^2 ∈ abscissae N:=by
  let t:=(3*x^2-N^2)/(2*y)
  let z:=((x^2+N^2)/(2*y))^2
  have slope:2*y*t=3*x^2-N^2:=by dsimp [t];field_simp
  have eq:z=t^2-2*x:=by
    dsimp [t,z]
    field_simp
    linear_combination 8*x*curve
  refine ⟨t*(z-x)+y,?_⟩
  change (t*(z-x)+y)^2=z*(z^2-N^2)
  linear_combination curve+(z-x)*slope-(z-x)^2*eq

private theorem self_two:padicValRat 2 (2:ℚ)=1:=padicValRat.self (by decide : 1<2)

theorem lower_valuation {N x:ℚ} (Np:0<N) (odd:Odd (padicValRat 2 N)) (hx:x∈squareAbscissae N):
    ∃z∈squareAbscissae N,padicValRat 2 z<padicValRat 2 x:=by
  obtain ⟨xp,⟨t,xt⟩,y,curve⟩:=hx
  have distinct:padicValRat 2 x≠padicValRat 2 N:=by
    obtain ⟨w,hw⟩:=odd
    rw [xt,padicValRat.pow,hw]
    norm_num
    omega
  have xn:x^2≠N^2:=by
    intro h
    have e:=congrArg (padicValRat 2) h
    rw [padicValRat.pow,padicValRat.pow] at e
    norm_num at e
    omega
  have diff:x^2-N^2≠0:=sub_ne_zero.mpr xn
  have yz:y≠0:=fun z=>by rw [z,zero_pow (by decide),eq_comm] at curve;exact mul_ne_zero xp.ne' diff curve
  have plus:0<x^2+N^2:=add_pos (sq_pos_of_pos xp) (sq_pos_of_pos Np)
  have ne:padicValRat 2 (x^2)≠padicValRat 2 (N^2):=by
    rw [padicValRat.pow,padicValRat.pow];norm_num;omega
  have plusV:=padicValRat.add_eq_min plus.ne' (pow_ne_zero _ xp.ne') (pow_ne_zero _ Np.ne') ne
  have minusV:=padicValRat.add_eq_min (p:=2) (q:=x^2) (r:=-(N^2))
    (by simpa only [←sub_eq_add_neg] using diff) (pow_ne_zero _ xp.ne') (neg_ne_zero.mpr (pow_ne_zero _ Np.ne'))
    (by rwa [padicValRat.neg])
  rw [←sub_eq_add_neg,padicValRat.neg] at minusV
  have same:=plusV.trans minusV.symm
  let u:ℚ:=(x^2+N^2)/(2*y)
  have nz:u≠0:=div_ne_zero plus.ne' (mul_ne_zero (by norm_num) yz)
  refine ⟨u^2,⟨sq_pos_of_ne_zero nz,⟨u,rfl⟩,double_formula curve yz⟩,?_⟩
  have factor:=congrArg (padicValRat 2) curve
  rw [padicValRat.pow,padicValRat.mul xp.ne' diff] at factor
  have cap:padicValRat 2 (x^2+N^2)≤padicValRat 2 (x^2):=plusV.trans_le (min_le_left ..)
  rw [padicValRat.pow] at cap
  dsimp only [u]
  rw [padicValRat.pow,padicValRat.div plus.ne' (mul_ne_zero (by norm_num) yz),padicValRat.mul (by norm_num : (2:ℚ)≠0) yz,self_two]
  norm_num at factor cap ⊢
  omega

theorem triangle_infinite {a b k N:ℚ} (kp:0<k) (Np:0<N) (odd:Odd (padicValRat 2 N))
    (py:a^2+b^2=k^2) (area:a*b=2*N):(abscissae N).Infinite:=by
  intro fin
  have sub:squareAbscissae N⊆abscissae N:=fun x hx=>hx.2.2
  obtain ⟨x,hx,low⟩:=Set.exists_min_image (squareAbscissae N) (padicValRat 2) (fin.subset sub) ⟨_,triangle_square kp py area⟩
  obtain ⟨z,hz,h⟩:=lower_valuation Np odd hx
  exact h.not_ge (low z hz)

theorem odd_twice {b:ℕ} (hp:0<b) (res:b%8=1):Odd (padicValRat 2 (2*(b:ℚ))):=by
  have nz:(b:ℚ)≠0:=by exact_mod_cast hp.ne'
  have v:padicValNat 2 b=0:=padicValNat.eq_zero_of_not_dvd (by omega)
  rw [padicValRat.mul (by norm_num) nz,self_two,padicValRat.of_nat,v]
  decide
end PowerfulEuclid.CongruentCurve
namespace PowerfulEuclid.CongruentCurve
open Set WeierstrassCurve

def twistCurve (N:ℚ):WeierstrassCurve ℚ:=⟨0,0,0,-N^2,0⟩
abbrev CurvePoint (N:ℚ):Type:=(twistCurve N).toAffine.Point
def abscissa {N:ℚ}:CurvePoint N→ℚ
  | .zero=>0
  | .some x _ _=>x

theorem curve_discriminant (N:ℚ):(twistCurve N).Δ=64*N^6:=by
  simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,twistCurve]
  <;> ring

theorem point_equation (N x y:ℚ):(twistCurve N).toAffine.Equation x y ↔ y^2=x*(x^2-N^2):=by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twistCurve,zero_mul,zero_add,add_zero,neg_mul]
  constructor <;> intro h <;> linear_combination h

theorem point_regular {N x y:ℚ} (Np:0<N):
    (twistCurve N).toAffine.Nonsingular x y ↔ y^2=x*(x^2-N^2):=by
  rw [←WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero,point_equation]
  rw [curve_discriminant];positivity

def doubledX (N x y:ℚ):ℚ:=((x^2+N^2)/(2*y))^2

theorem group_double_x {N x y:ℚ} (Np:0<N) (reg:(twistCurve N).toAffine.Nonsingular x y) (nz:y≠0):
    abscissa ((WeierstrassCurve.Affine.Point.some x y reg:CurvePoint N)+.some x y reg)=doubledX N x y:=by
  have neg:(twistCurve N).toAffine.negY x y= -y:=by simp [WeierstrassCurve.Affine.negY,twistCurve]
  have dne:y≠(twistCurve N).toAffine.negY x y:=by rw [neg];exact fun h=>nz (by linarith)
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne dne]
  change (twistCurve N).toAffine.addX x x ((twistCurve N).toAffine.slope x x y y)=_
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl dne,neg]
  simp only [WeierstrassCurve.Affine.addX,twistCurve,zero_mul,add_zero,sub_zero,zero_add,sub_neg_eq_add]
  unfold doubledX
  have eq:=(point_regular Np).mp reg
  rw [←two_mul y]
  field_simp
  linear_combination -8*x*eq

theorem double_positive {N x y:ℚ} (Np:0<N) (nz:y≠0):0<doubledX N x y:=by
  apply sq_pos_of_ne_zero
  exact div_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos Np))) (mul_ne_zero (by norm_num) nz)

theorem double_valuation {N x y:ℚ} (Np:0<N) (nz:y≠0) (eq:y^2=x*(x^2-N^2))
    (different:padicValRat 2 x≠padicValRat 2 N):
    padicValRat 2 (doubledX N x y)=min (2*padicValRat 2 x) (2*padicValRat 2 N)-padicValRat 2 x-2:=by
  have nzprod:x*(x^2-N^2)≠0:=eq ▸ pow_ne_zero 2 nz
  obtain ⟨xn,dn⟩:=mul_ne_zero_iff.mp nzprod
  have plus:0<x^2+N^2:=add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos Np)
  have vdiff:padicValRat 2 (x^2)≠padicValRat 2 (N^2):=by rw [padicValRat.pow,padicValRat.pow];norm_num;omega
  have vp:=padicValRat.add_eq_min plus.ne' (pow_ne_zero 2 xn) (pow_ne_zero 2 Np.ne') vdiff
  have vm:=padicValRat.add_eq_min (p:=2) (q:=x^2) (r:=-(N^2)) (by simpa [sub_eq_add_neg] using dn)
    (pow_ne_zero 2 xn) (neg_ne_zero.mpr (pow_ne_zero 2 Np.ne')) (by rwa [padicValRat.neg])
  rw [←sub_eq_add_neg,padicValRat.neg] at vm
  have factor:=congrArg (padicValRat 2) eq
  rw [padicValRat.pow,padicValRat.mul xn dn,vm] at factor
  have two:padicValRat 2 (2:ℚ)=1:=padicValRat.self (by decide : 1<2)
  rw [doubledX,padicValRat.pow,padicValRat.div plus.ne' (mul_ne_zero (by norm_num) nz),
    padicValRat.mul (by norm_num : (2:ℚ)≠0) nz,two,vp]
  simp only [padicValRat.pow,Nat.cast_ofNat] at factor ⊢
  omega
end PowerfulEuclid.CongruentCurve
namespace PowerfulEuclid.CongruentCurve
open Set WeierstrassCurve

private theorem square_differs {N x:ℚ} (odd:Odd (padicValRat 2 N)) (sq:∃t:ℚ,x=t^2):
    padicValRat 2 x≠padicValRat 2 N:=by
  obtain ⟨t,rfl⟩:=sq
  obtain ⟨z,eq⟩:=odd
  rw [padicValRat.pow,eq]
  norm_num
  omega

set_option maxHeartbeats 1800000 in
theorem nontorsion_of_y_ne {N x y:ℚ} (Np:0<N) (odd:Odd (padicValRat 2 N))
    (reg:(twistCurve N).toAffine.Nonsingular x y) (nz:y≠0):
    ¬IsOfFinAddOrder (Affine.Point.some x y reg:CurvePoint N):=by
  intro tors
  let P:CurvePoint N:=.some x y reg
  let C:=AddSubgroup.zmultiples P
  let _ : Finite C:=Finite.of_equiv _ (finEquivZMultiples tors)
  have inC:P∈C:=AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩
  let S:Set C:={q|0<abscissa q.1 ∧ ∃t:ℚ,abscissa q.1=t^2}
  have doubled {a b:ℚ} (r:(twistCurve N).toAffine.Nonsingular a b) (member:(Affine.Point.some a b r:CurvePoint N)∈C) (yb:b≠0):
      (⟨(Affine.Point.some a b r:CurvePoint N)+.some a b r,C.add_mem member member⟩:C)∈S:=by
    change 0<abscissa ((Affine.Point.some a b r:CurvePoint N)+.some a b r) ∧ _
    rw [group_double_x Np r yb]
    refine ⟨double_positive Np yb,?_,?_⟩
    · exact (a^2+N^2)/(2*b)
    · rfl
  have nonempty:S.Nonempty:=⟨_,doubled reg inC nz⟩
  obtain ⟨⟨q,mq⟩,hq,least⟩:=Set.exists_min_image S (fun q=>padicValRat 2 (abscissa q.1)) (Set.toFinite S) nonempty
  cases q with
  | zero=>exact (lt_irrefl (0:ℚ)) hq.1
  | some a b r=>
    have pos:0<a:=hq.1
    have neq:=square_differs odd (show ∃t:ℚ,a=t^2 from hq.2)
    have eq:=(point_regular Np).mp r
    have bn:b≠0:=by
      rintro rfl
      have e:a^2=N^2:=by
        have prod:a*(a^2-N^2)=0:=by simpa using eq.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left pos.ne')
      have v:=congrArg (padicValRat 2) e
      simp only [padicValRat.pow,Nat.cast_ofNat] at v
      omega
    have min_:=least _ (doubled r mq bn)
    change padicValRat 2 a≤padicValRat 2 (abscissa ((Affine.Point.some a b r:CurvePoint N)+.some a b r)) at min_
    rw [group_double_x Np r bn,double_valuation Np bn eq neq] at min_
    have le:=min_le_left (2*padicValRat 2 a) (2*padicValRat 2 N)
    omega

theorem torsion_iff_y_zero {N x y:ℚ} (Np:0<N) (odd:Odd (padicValRat 2 N))
    (reg:(twistCurve N).toAffine.Nonsingular x y):
    IsOfFinAddOrder (Affine.Point.some x y reg:CurvePoint N) ↔ y=0:=by
  constructor
  · intro tor;by_contra bad;exact nontorsion_of_y_ne Np odd reg bad tor
  · rintro rfl
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨2,by decide,?_⟩
    rw [two_nsmul]
    apply Affine.Point.add_self_of_Y_eq
    simp [Affine.negY,twistCurve]

theorem torsion_only_implies_three {N:ℚ} (Np:0<N) (odd:Odd (padicValRat 2 N))
    (rank:∀P:CurvePoint N,IsOfFinAddOrder P):abscissae N={-N,0,N}:=by
  ext x
  simp only [abscissae,Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,eq⟩
    have reg:=(point_regular Np).mpr eq
    have yz:=(torsion_iff_y_zero Np odd reg).mp (rank _)
    subst y
    have product:x*(x-N)*(x+N)=0:=by linear_combination -eq
    rcases mul_eq_zero.mp product with left|right
    · rcases mul_eq_zero.mp left with z|z
      · exact Or.inr (Or.inl z)
      · exact Or.inr (Or.inr (sub_eq_zero.mp z))
    · exact Or.inl (by linarith)
  · rintro (rfl|rfl|rfl) <;> exact ⟨0,by ring⟩
end PowerfulEuclid.CongruentCurve

open PowerfulEuclid.CongruentCurve
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1.H2:=by
  intro b hp res rank
  exact torsion_only_implies_three (N:=2*(b:ℚ)) (by positivity) (odd_twice hp res) rank
