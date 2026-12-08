import RotationConvergents
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace Pair
variable {α : ℝ}

theorem coordinates (v : Pair α) (Q P : ℤ) :
    ∃ c d : ℤ, Q=c*v.q+d*v.r ∧ P=c*v.p+d*v.b := by
  let c:=Q*v.b-P*(v.r:ℤ)
  let d:=P*(v.q:ℤ)-Q*v.p
  rcases v.unit with h|h
  · refine ⟨c,d,?_,?_⟩ <;> dsimp [c,d]
    · linear_combination -Q*h
    · linear_combination -P*h
  · refine ⟨-c,-d,?_,?_⟩ <;> dsimp [c,d]
    · linear_combination Q*h
    · linear_combination P*h

theorem combination_signs {q r Q c d : ℤ} (qp : 0 < q) (rp : 0 < r)
    (lo : 0 < Q) (hi : Q < r) (eq : Q=c*q+d*r) :
    (1 ≤ c ∧ d ≤ 0) ∨ (c ≤ -1 ∧ 1 ≤ d) := by
  have not_large (h : 0 ≤ c) (k : 1 ≤ d) : False := by
    have a:=mul_nonneg h qp.le
    have b:=mul_le_mul_of_nonneg_right k rp.le
    linarith only [a,b,eq,hi]
  have not_small (h : c ≤ 0) (k : d ≤ 0) : False := by
    have a:=mul_nonpos_of_nonpos_of_nonneg h qp.le
    have b:=mul_nonpos_of_nonpos_of_nonneg k rp.le
    linarith only [a,b,eq,lo]
  by_cases h : 1 ≤ d
  · have neg : ¬0 ≤ c := fun hc=>not_large hc h
    exact Or.inr ⟨by omega,h⟩
  · have dn : d ≤ 0 := by omega
    have pos : ¬c ≤ 0 := fun hc=>not_small hc dn
    exact Or.inl ⟨by omega,dn⟩

theorem same_abs {v w : ℝ} (h : 0 ≤ v*w) : |v+w|=|v|+|w| := by
  rcases mul_nonneg_iff.mp h with ⟨vp,wp⟩|⟨vn,wn⟩
  · rw [abs_of_nonneg vp,abs_of_nonneg wp,abs_of_nonneg (add_nonneg vp wp)]
  · rw [abs_of_nonpos vn,abs_of_nonpos wn,abs_of_nonpos (add_nonpos vn wn)];ring

theorem best (v : Pair α) (Q P : ℤ) (lo : 0 < Q) (hi : Q < v.r) :
    |err α v.q v.p| ≤ |(Q:ℝ)*α-P| := by
  obtain ⟨c,d,hQ,hP⟩:=v.coordinates Q P
  obtain signs:=combination_signs (by exact_mod_cast v.positive) (by exact_mod_cast v.positive.trans v.ascending) lo hi hQ
  have cn : 1 ≤ |(c:ℝ)| := by
    rcases signs with ⟨h,_⟩|⟨h,_⟩
    · exact (by exact_mod_cast h : (1:ℝ) ≤ c).trans (le_abs_self _)
    · have g:(c:ℝ) ≤ -1:=by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [g])]
      linarith only [g]
  have cd : (c:ℝ)*d ≤ 0 := by
    rcases signs with ⟨h,k⟩|⟨h,k⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (by omega : 0 ≤ c)) (by exact_mod_cast k)
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : c ≤ 0)) (by exact_mod_cast (by omega : 0 ≤ d))
  have rep : (Q:ℝ)*α-P=(c:ℝ)*err α v.q v.p+(d:ℝ)*err α v.r v.b := by
    rw [hQ,hP];unfold err;push_cast;ring
  have aligned : 0 ≤ ((c:ℝ)*err α v.q v.p)*((d:ℝ)*err α v.r v.b) := by
    calc 0 ≤ ((c:ℝ)*d)*(err α v.q v.p*err α v.r v.b) := mul_nonneg_of_nonpos_of_nonpos cd v.opposite.le
         _ = _ := by ring
  rw [rep,same_abs aligned,abs_mul,abs_mul]
  have x:=mul_le_mul_of_nonneg_right cn (abs_nonneg (err α v.q v.p))
  have y:=mul_nonneg (abs_nonneg (d:ℝ)) (abs_nonneg (err α v.r v.b))
  linarith only [x,y]

theorem length_bound (v : Pair α) (irr : Irrational α) :
    |err α v.r v.b|+|err α (v.next irr).r (v.next irr).b| ≤ |err α v.q v.p| := by
  change |err α v.r v.b|+|err α (v.q+v.coefficient*v.r) (v.p+(v.coefficient:ℤ)*v.b)| ≤ _
  rw [error_combination,v.residual.1]
  have c:(1:ℝ) ≤ v.coefficient:=by exact_mod_cast v.coeff_pos
  have h:=mul_le_mul_of_nonneg_right c (abs_nonneg (err α v.r v.b))
  linarith only [h]

#print axioms best
end Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

