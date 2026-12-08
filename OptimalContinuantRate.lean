import SharpContinuantGrowth
namespace MinkowskiSeparation.RunGrowth.Continuant

theorem sharp_lower (rs:List ℕ) (pos:∀r∈rs,0<r):sharpRate^score rs ≤ ((den rs).1:ℝ):=by
  have ord:((den rs).2:ℝ) ≤ (den rs).1:=by exact_mod_cast order rs pos
  obtain ⟨_,_,tl,_,ul,_,vl,_⟩:=parameter_intervals
  have tp:0≤tSlope:=by linarith only [tl]
  have vp:0≤vSlope:=by linarith only [vl]
  have qp:0≤((den rs).1:ℝ):=by positivity
  have one:0<exactForm 1 1:=by unfold exactForm;apply lt_min <;> linarith only [tl,ul,vl]
  apply (mul_le_mul_iff_left₀ one).mp
  apply (exact_accumulated rs pos).trans
  unfold exactForm
  rw [mul_min_of_nonneg _ _ qp]
  apply min_le_min
  · simp only [mul_one];nlinarith only [mul_le_mul_of_nonneg_left ord tp]
  · simp only [mul_one];nlinarith only [mul_le_mul_of_nonneg_left ord vp]

def extremalRuns:ℕ→List ℕ
  | 0=>[]
  | n+1=>1::2::extremalRuns n

theorem extremal_score (n:ℕ):score (extremalRuns n)=6*n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change 2+(4+score (extremalRuns n))=6*(n+1)
    omega

theorem extremal_positive (n:ℕ):∀r∈extremalRuns n,0<r:=by
  induction n with
  | zero=>simp [extremalRuns]
  | succ n ih=>intro r hr;simp only [extremalRuns,List.mem_cons] at hr;rcases hr with rfl|rfl|h <;> first | decide | exact ih _ h

theorem extremal_upper (n:ℕ):
    ((den (extremalRuns n)).1:ℝ) ≤ 2*lambda^n ∧
    ((den (extremalRuns n)).2:ℝ) ≤ 2*(lambda-3)*lambda^n:=by
  have root:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have lo:(7/2:ℝ)≤lambda:=by unfold lambda;nlinarith only [root,Real.sqrt_nonneg 3]
  have rel:lambda*(lambda-3)=lambda-1:=by unfold lambda;nlinarith only [root]
  induction n with
  | zero=>simp only [extremalRuns,den,Nat.cast_one,pow_zero,mul_one];constructor <;> linarith only [lo]
  | succ n ih=>
    simp only [extremalRuns,den,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.one_mul,pow_succ]
    constructor
    · linarith only [ih.1,ih.2]
    · nlinarith only [ih.1,ih.2,congrArg (fun a:ℝ=>a*lambda^n) rel]

theorem optimal_rate {s C:ℝ} (cp:0<C) (universal:∀ rs:List ℕ,(∀r∈rs,0<r) →
    s^score rs ≤ C*((den rs).1:ℝ)):s ≤ sharpRate:=by
  by_contra! larger
  have apos:0<sharpRate:=lt_of_lt_of_le (by norm_num : (0:ℝ)<124544/100000) parameter_intervals.1
  have lp:0<lambda:=by unfold lambda;positivity
  let D:=s^6/lambda
  have grow:1<D:=by
    apply (one_lt_div lp).mpr;rw [←root_six];exact pow_lt_pow_left₀ larger apos.le (by decide)
  obtain ⟨n,far⟩:=pow_unbounded_of_one_lt (2*C) grow
  have bound:=(universal (extremalRuns n) (extremal_positive n)).trans (mul_le_mul_of_nonneg_left (extremal_upper n).1 cp.le)
  rw [extremal_score,pow_mul] at bound
  have small:D^n≤2*C:=by
    dsimp only [D];rw [div_pow]
    apply (div_le_iff₀ (pow_pos lp n)).mpr
    linarith only [bound]
  exact (not_lt_of_ge small) far

#print axioms sharp_lower
#print axioms extremal_score
#print axioms extremal_upper
#print axioms optimal_rate
end MinkowskiSeparation.RunGrowth.Continuant

