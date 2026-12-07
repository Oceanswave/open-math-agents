import RunGrowthPotential
namespace MinkowskiSeparation.RunGrowth
/-- If normalized maximum denominators stay bounded, every sufficiently long
prefix has more than one percent of its digits in runs of length at least five. -/
theorem long_fraction (K:ℕ) : ∃ N:ℕ,∀ rs:List ℕ,(∀ r∈rs,0<r) → N ≤ rs.sum →
    (den rs).1^2 ≤ K*2^rs.sum → rs.sum < 100*long rs:=by
  let a:ℝ:=71/50
  let A:ℝ:=a^198/2^100
  have ag:1 ≤ a:=by norm_num [a]
  have gt:1 < A:=by norm_num [A,a]
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt ((4*(K:ℝ))^100) gt
  refine ⟨N,?_⟩
  intro rs pos early slow
  by_contra! few
  let n:=rs.sum
  let g:=good rs
  have sum:=split_digits rs
  have count:198*n ≤ 200*g:=by dsimp [n,g];omega
  have grow:a^g ≤ 2*(den rs).1:=growth_bound rs pos
  have sqR:((den rs).1:ℝ)^2 ≤ (K:ℝ)*2^n:=by exact_mod_cast slow
  have sq:a^(g*2) ≤ (4*(K:ℝ))*2^n:=by
    rw [pow_mul]
    have v:=pow_le_pow_left₀ (show 0 ≤ a^g by positivity) grow 2
    nlinarith only [v,sqR]
  have all:=pow_le_pow_left₀ (show 0 ≤ a^(g*2) by positivity) sq 100
  rw [←pow_mul,mul_pow,←pow_mul,show g*2*100=200*g by omega] at all
  have lower:a^(198*n) ≤ a^(200*g):=pow_le_pow_right₀ ag count
  have stop:A^n ≤ (4*(K:ℝ))^100:=by
    dsimp only [A];rw [div_pow,←pow_mul,←pow_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [Nat.mul_comm 100 n] using lower.trans all
  have later:A^N ≤ A^n:=pow_le_pow_right₀ gt.le early
  exact (not_lt_of_ge (later.trans stop)) hN
#print axioms long_fraction
end MinkowskiSeparation.RunGrowth

