import FiniteWidthSplit
open private MinkowskiSeparation.Bisection.absolute_narrow from CanonicalAreaCriterion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

def forkEnd (n:ℕ):ℕ:=max (18+n) (Nat.log 2 (2*dyadicCost (17+n))+1)

private theorem no_split {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (wx:x∈cell 16 27549) (wy:y∈cell 16 27549) (fx:f x=x) (fy:f y=y)
    {n i:ℕ} (X:x∈cell (16+n+1) (2*i)) (Y:y∈cell (16+n+1) (2*i+1)) (xy:x < y)
    (which:z=x ∨ z=y) (hz:∀ j,z∈bracket j) (fz:f z=z)
    (thin:∀ m:ℕ,16+n ≤ m → m < forkEnd n → narrowAt z m):False:=by
  let N:=17+n
  let t:=((2*i+1:ℕ):ℝ)/(2:ℝ)^N
  have size:16+n+2 ≤ forkEnd n:=(show 16+n+2 ≤ 18+n by omega).trans (le_max_left ..)
  have bound:=split_finite hf wx wy fx fy X Y xy which size thin
  have e:N=16+n+1:=by dsimp [N];omega
  have between:x ≤ t ∧ t ≤ y:=by
    constructor
    · simpa only [t,e,Nat.cast_add,Nat.cast_one] using X.2
    · simpa only [t,e] using Y.1
  have far:=all_dyadic_gap hf fz hz (show 16 ≤ N by dsimp [N];omega) (2*i+1)
  change 1/(dyadicCost N:ℝ) ≤ |z-t| at far
  have side:|z-t| ≤ y-x:=by
    rcases which with rfl|rfl
    · rw [abs_of_nonpos (sub_nonpos.mpr between.1)];linarith only [between.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr between.2)];linarith only [between.1]
  have pp:(0:ℝ) < dyadicCost N:=by
    have fp:0 < Nat.fib (N+2):=Nat.fib_pos.mpr (by omega)
    have cp:0 < dyadicCost N:=by unfold dyadicCost;positivity
    exact_mod_cast cp
  have sep:1 ≤ (y-x)*(dyadicCost N:ℝ):=(div_le_iff₀ pp).mp (far.trans side)
  have up:2*dyadicCost N < 2^(forkEnd n):=
    (Nat.lt_pow_succ_log_self (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have large_scale:2*(dyadicCost N:ℝ) < (2:ℝ)^(forkEnd n):=by exact_mod_cast up
  have sc:0 ≤ (2:ℝ)^(forkEnd n):=by positivity
  have a:=mul_le_mul_of_nonneg_left sep sc
  have b:=mul_le_mul_of_nonneg_right bound pp.le
  nlinarith only [a,b,large_scale]

theorem finite_fork_exclusion {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ t,x∈bracket t) (n:ℕ)
    (ok:∀ k:ℕ,n ≤ k → 16+k < forkEnd n → 6*(2:ℤ)^(16+k) < denProduct k)
    {y:ℝ} (off:y∈discarded n) (fy:f y=y):False:=by
  have wx:=seed 0 (hx 0)
  have wy:=discarded_seed n off
  have thin:∀ m:ℕ,16+n ≤ m → m < forkEnd n → narrowAt x m:=by
    intro m lo hi
    have e:16+(m-16)=m:=by omega
    rw [←e]
    exact MinkowskiSeparation.Bisection.absolute_narrow hf fx hx _ (ok _ (by omega) (by omega))
  have keep:=hx (n+1)
  have ne:x≠y:=by intro eq;exact disjoint_at_fixed hf fx n keep (eq ▸ off)
  let s:=path n
  have order {a b:ℝ} {m i:ℕ} (l:a∈cell m i) (r:b∈cell m (i+1)) (different:a≠b):a < b:=by
    apply lt_of_le_of_ne _ different
    exact l.2.trans (by simpa only [Nat.cast_add,Nat.cast_one] using r.1)
  change x∈cell (16+n+1) (if takeLeft s then s.left else s.right).j at keep
  change y∈cell (16+n+1) (if takeLeft s then 2*s.j+1 else 2*s.j) at off
  by_cases dir:takeLeft s
  · simp only [if_pos dir,Box.left] at keep off
    exact no_split hf wx wy fx fy keep off (order keep off ne) (Or.inl rfl) hx fx thin
  · simp only [if_neg dir,Box.right] at keep off
    exact no_split hf wy wx fy fx off keep (order off keep ne.symm) (Or.inr rfl) hx fx thin

theorem five_of_fork_windows (h:∀ n:ℕ,3000000 ≤ 16+n → passes (registers n) →
    ∀ k:ℕ,n ≤ k → 16+k < forkEnd n → 6*(2:ℤ)^(16+k) < denProduct k):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_sharp_iff.mpr
  intro n late pass
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  apply (sibling_test hf n).mpr
  intro y hy fy
  exact finite_fork_exclusion hf fx hx n (h n late pass) hy fy

#print axioms finite_fork_exclusion
#print axioms five_of_fork_windows
end MinkowskiSeparation.Bisection

