import LongRunFrequency
import RunWordMesh
namespace MinkowskiSeparation.RunGrowth
theorem min_growth (rs:List ℕ) (pos:∀ r∈rs,0<r) :
    (71/50:ℝ)^(good rs) ≤ 9*(den rs).2:=by
  cases rs with
  | nil=>norm_num [den,good]
  | cons r rs=>
    have tail:=growth_bound rs (fun t ht=>pos t (by simp [ht]))
    have count:(if r ≤ 4 then r else 0) ≤ 4:=by split <;> omega
    have a:(71/50:ℝ)^(if r ≤ 4 then r else 0) ≤ (71/50:ℝ)^4:=
      pow_le_pow_right₀ (by norm_num) count
    rw [good,pow_add]
    change _ ≤ 9*((den rs).1:ℝ)
    calc
      _ ≤ (71/50:ℝ)^4*(2*(den rs).1):=mul_le_mul a tail (by positivity) (by positivity)
      _ ≤ _:=by norm_num;nlinarith only [Nat.cast_nonneg (α:=ℝ) (den rs).1]

noncomputable def rate : ℝ := (71/50:ℝ)^198/2^100

theorem density_budget {K:ℕ} {rs:List ℕ} (pos:∀ r∈rs,0<r)
    (slow:(den rs).2^2 ≤ K*2^rs.sum) (few:100*long rs ≤ rs.sum) :
    rate^rs.sum ≤ (81*(K:ℝ))^100:=by
  let a:ℝ:=71/50
  let A:ℝ:=a^198/2^100
  have ag:1 ≤ a:=by norm_num [a]
  let n:=rs.sum
  let g:=good rs
  have sum:=split_digits rs
  have count:198*n ≤ 200*g:=by dsimp [n,g];omega
  have grow:a^g ≤ 9*(den rs).2:=min_growth rs pos
  have sqR:((den rs).2:ℝ)^2 ≤ (K:ℝ)*2^n:=by exact_mod_cast slow
  have sq:a^(g*2) ≤ (81*(K:ℝ))*2^n:=by
    rw [pow_mul]
    have v:=pow_le_pow_left₀ (show 0 ≤ a^g by positivity) grow 2
    nlinarith only [v,sqR]
  have all:=pow_le_pow_left₀ (show 0 ≤ a^(g*2) by positivity) sq 100
  rw [←pow_mul,mul_pow,←pow_mul,show g*2*100=200*g by omega] at all
  have lower:a^(198*n) ≤ a^(200*g):=pow_le_pow_right₀ ag count
  have stop:A^n ≤ (81*(K:ℝ))^100:=by
    dsimp only [A];rw [div_pow,←pow_mul,←pow_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [Nat.mul_comm 100 n] using lower.trans all
  exact stop

theorem low_den_long (K:ℕ) : ∃ N:ℕ,∀ rs:List ℕ,(∀ r∈rs,0<r) → N ≤ rs.sum →
    (den rs).2^2 ≤ K*2^rs.sum → rs.sum < 100*long rs:=by
  have gt:1 < rate:=by norm_num [rate]
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt ((81*(K:ℝ))^100) gt
  refine ⟨N,?_⟩
  intro rs pos early slow
  by_contra! few
  exact (not_lt_of_ge ((pow_le_pow_right₀ gt.le early).trans (density_budget pos slow few))) hN

theorem explicit_threshold {rs:List ℕ} (pos:∀ r∈rs,0<r) (early:6300 ≤ rs.sum)
    (slow:(den rs).2^2 ≤ 4*2^rs.sum) : rs.sum < 100*long rs:=by
  have gt:(28/25:ℝ) ≤ rate:=by norm_num [rate]
  have d:(2:ℝ) ≤ rate^7:=(by norm_num : (2:ℝ) ≤ (28/25)^7).trans (pow_le_pow_left₀ (by norm_num) gt 7)
  have lp:(1:ℝ) ≤ rate:=(by norm_num : (1:ℝ) ≤ 28/25).trans gt
  have lim:(81*(4:ℝ))^100 < rate^rs.sum:=calc
    _ < (2^9:ℝ)^100:=pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
    _ = (2:ℝ)^900:=by rw [←pow_mul]
    _ ≤ (rate^7)^900:=pow_le_pow_left₀ (by norm_num) d 900
    _ = rate^6300:=by rw [←pow_mul]
    _ ≤ rate^rs.sum:=pow_le_pow_right₀ lp early
  by_contra! few
  exact (not_lt_of_ge (density_budget pos slow few)) lim

theorem minimum (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r) :
    min (mesh rs.sum (index bit rs)).b (mesh rs.sum (index bit rs)).d=(den rs).2:=by
  obtain ⟨a,b⟩:=endpoints rs bit
  rw [a,b]
  cases bit <;> simpa using (order rs pos)
#print axioms low_den_long
end MinkowskiSeparation.RunGrowth

