import TwistGroupDoubling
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
#print axioms nontorsion_of_y_ne
#print axioms torsion_iff_y_zero
#print axioms torsion_only_implies_three
end PowerfulEuclid.CongruentCurve
