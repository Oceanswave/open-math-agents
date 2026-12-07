import QuestionDerivativeGap
open private MinkowskiSeparation.FareySlopes.cell_slope from QuestionDerivativeGap
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
open MinkowskiSeparation.FareySlopes
open MinkowskiSeparation.Bisection.FanDecision

theorem canonical_nondifferentiable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n):¬DifferentiableAt ℝ f x:=by
  intro diff
  let L:=deriv f x
  have der:HasDerivAt f L x:=diff.hasDerivAt
  obtain ⟨δ,dp,bound⟩:=near_derivative der (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨n,small⟩:=exists_nat_one_div_lt dp
  let N:=16+n
  let j:=(path n).j
  have close:1/((N:ℝ)+1) < δ:=lt_of_le_of_lt (one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast (show n+1 ≤ N+1 by dsimp [N];omega))) small
  obtain ⟨sz,lo,hi⟩:=fixed_bounds hf (seed 0 (hx 0)) fx (hx n)
  obtain ⟨_,upper⟩:=MinkowskiSeparation.FareySlopes.cell_slope hf bound sz lo hi close
  have eq:path n=mesh N j:=(shape n).1
  change ((mesh N j).b:ℝ)*(mesh N j).d ≤ (L+1/2)*(mesh N j).m at upper
  rw [←eq] at upper
  have low:((path n).m:ℝ) ≤ ((path n).b:ℝ)*(path n).d:=by
    rw [show (path n).m=2^N from congrArg Box.m eq];exact_mod_cast product_large n
  have pos:0 < ((path n).m:ℝ):=by rw [show (path n).m=2^N from congrArg Box.m eq];positivity
  have one:1 ≤ L+1/2:=le_of_mul_le_mul_right (by simpa only [one_mul] using (low.trans upper) : 1*((path n).m:ℝ) ≤ _) pos
  have dom:=unit (seed 0 (hx 0))
  exact no_positive_derivative hf ⟨dom.1.le,by linarith [dom.2]⟩ (by linarith : 0 < L) der

noncomputable def lowEnd (n:ℕ):ℝ:=((path n).j:ℝ)/2^(16+n)
noncomputable def highEnd (n:ℕ):ℝ:=(((path n).j:ℝ)+1)/2^(16+n)

theorem endpoint_crossing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    f (lowEnd n) < lowEnd n ∧ highEnd n < f (highEnd n):=by
  let N:=16+n
  let j:=(path n).j
  obtain ⟨eq,sz⟩:=shape n
  have ss:=signs n
  rw [eq] at ss
  obtain ⟨l,r⟩:=ss
  change j*(vertex N j).2 ≤ 2^N*(vertex N j).1 at l
  change 2^N*(vertex N (j+1)).1 ≤ (j+1)*(vertex N (j+1)).2 at r
  have P:0<(2:ℝ)^N:=by positivity
  have A:0<((vertex N j).2:ℝ):=by exact_mod_cast positive N j
  have B:0<((vertex N (j+1)).2:ℝ):=by exact_mod_cast positive N (j+1)
  have left:lowEnd n ≤ point N j:=by
    apply (div_le_div_iff₀ P A).mpr
    rw [mul_comm ((vertex N j).1:ℝ)];exact_mod_cast l
  have right:point N (j+1) ≤ highEnd n:=by
    apply (div_le_div_iff₀ B P).mpr
    rw [mul_comm ((vertex N (j+1)).1:ℝ)];exact_mod_cast r
  have order:lowEnd n ≤ highEnd n:=by dsimp [lowEnd,highEnd];gcongr;linarith
  have la:=unit (seed n (show lowEnd n∈bracket n from ⟨le_rfl,order⟩))
  have hb:=unit (seed n (show highEnd n∈bracket n from ⟨order,le_rfl⟩))
  change j < 2^N at sz
  obtain ⟨lp,fl⟩:=mesh_value hf sz.le
  obtain ⟨rp,fr⟩:=mesh_value hf (show j+1 ≤ 2^N by omega)
  have first:=Orbit.increasing hf (show lowEnd n∈Icc (0:ℝ) 1 from ⟨la.1.le,by linarith [la.2]⟩) lp left
  have last:=Orbit.increasing hf rp (show highEnd n∈Icc (0:ℝ) 1 from ⟨hb.1.le,by linarith [hb.2]⟩) right
  rw [fl] at first
  rw [fr,Nat.cast_add,Nat.cast_one] at last
  refine ⟨lt_of_le_of_ne first ?_,lt_of_le_of_ne last ?_⟩
  · intro same;exact Orbit.no_left_dyadic hf la same N j rfl
  · intro same;apply Orbit.no_left_dyadic hf hb same.symm N (j+1);simp only [highEnd,j,N,Nat.cast_add,Nat.cast_one]

theorem canonical_both_signs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) {ε:ℝ} (ep:0 < ε):
    ∃ a b:ℝ,x-ε < a ∧ a < x ∧ x < b ∧ b < x+ε ∧ f a < a ∧ b < f b:=by
  obtain ⟨n,small⟩:=pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
  have P:0 < (2:ℝ)^(16+n):=by positivity
  have bigger:(2:ℝ)^n ≤ 2^(16+n):=pow_le_pow_right₀ (by norm_num) (by omega)
  have thin:1/(2:ℝ)^(16+n) < ε:=(div_lt_iff₀ P).mpr (by linarith only [(div_lt_iff₀ ep).mp (small.trans_le bigger)])
  have dist:highEnd n-lowEnd n=1/(2:ℝ)^(16+n):=by dsimp [lowEnd,highEnd];ring
  have loc:lowEnd n ≤ x ∧ x ≤ highEnd n:=hx n
  obtain ⟨l,r⟩:=endpoint_crossing hf n
  have lo:lowEnd n < x:=lt_of_le_of_ne loc.1 (by intro e;rw [e,fx] at l;exact lt_irrefl _ l)
  have hi:x < highEnd n:=lt_of_le_of_ne loc.2 (by intro e;rw [←e,fx] at r;exact lt_irrefl _ r)
  exact ⟨_,_,by linarith only [dist,thin,hi],lo,hi,by linarith only [dist,thin,lo],l,r⟩

#print axioms canonical_nondifferentiable
#print axioms canonical_both_signs
end MinkowskiSeparation.Bisection


