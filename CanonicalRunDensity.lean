import EveryRunWord
import CanonicalDigitDensity
namespace MinkowskiSeparation.RunGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820
private theorem slopes (r:ℕ):
    (r:ℚ)+1/5 ≤ (209/100:ℚ)*(6/5:ℚ)^r ∧
    (r:ℚ)+6/5 ≤ (6/5:ℚ)*((209/100:ℚ)*(6/5:ℚ)^r):=by
  induction r with
  | zero=>norm_num
  | succ r ih=>
    by_cases small:r ≤ 5
    · interval_cases r <;> norm_num
    · have late:(6:ℚ) ≤ r:=by exact_mod_cast (by omega : 6 ≤ r)
      rw [pow_succ,Nat.cast_succ]
      constructor <;> linarith only [ih.1,ih.2,late]

private def size (rs:List ℕ):ℚ:=((den rs).1:ℚ)+((den rs).2:ℚ)/5

private theorem run_bound (rs:List ℕ) (pos:∀ r∈rs,0 < r):
    size rs ≤ (6/5:ℚ)*(6/5:ℚ)^rs.sum*(209/100:ℚ)^rs.length:=by
  induction rs with
  | nil=>norm_num [size,den]
  | cons r rs ih=>
    have tail:∀ t∈rs,0 < t:=fun t ht=>pos t (List.mem_cons_of_mem _ ht)
    let Q:ℚ:=(den rs).1
    let P:ℚ:=(den rs).2
    have ord:P ≤ Q:=by dsimp [Q,P];exact_mod_cast order rs tail
    have pp:0 ≤ P:=by dsimp [P];positivity
    obtain ⟨h0,h1⟩:=slopes r
    have w:((r:ℚ)*Q+P)+Q/5 ≤ ((209/100:ℚ)*(6/5:ℚ)^r)*(Q+P/5):=by
      nlinarith only [mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr ord),mul_le_mul_of_nonneg_right h1 pp]
    have step:size (r::rs) ≤ ((209/100:ℚ)*(6/5:ℚ)^r)*size rs:=by
      simpa only [size,den,Nat.cast_add,Nat.cast_mul,Q,P] using w
    calc
      _ ≤ _:=step
      _ ≤ ((209/100:ℚ)*(6/5:ℚ)^r)*((6/5:ℚ)*(6/5:ℚ)^rs.sum*(209/100:ℚ)^rs.length):=
        mul_le_mul_of_nonneg_left (ih tail) (by positivity)
      _ = _:=by simp only [List.sum_cons,List.length_cons,pow_add,pow_succ];ring

private theorem number_of_runs {n k:ℕ} (big:417 ≤ n)
    (sizeBound:(2:ℚ)^n ≤ ((6/5:ℚ)*(6/5:ℚ)^n*(209/100:ℚ)^k)^2):2*n < 9*k:=by
  let t:ℚ:=6/5
  let s:ℚ:=209/100
  let A:ℚ:=2^9/(t^18*s^4)
  have one:1 ≤ A:=by norm_num [A,t,s]
  have cut:t^18 < A^417:=by decide +kernel
  by_contra! few
  have high:=pow_le_pow_left₀ (show (0:ℚ) ≤ 2^n by positivity) sizeBound 9
  change ((2:ℚ)^n)^9 ≤ ((t*t^n*s^k)^2)^9 at high
  simp only [mul_pow,←pow_mul] at high
  have len:s^(k*2*9) ≤ s^(4*n):=pow_le_pow_right₀ (by norm_num [s]) (by omega)
  have end_:A^n ≤ t^18:=by
    dsimp only [A]
    rw [div_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
    apply (div_le_iff₀ (by dsimp [s,t];positivity)).mpr
    rw [show 9*n=n*9 by omega,show 18*n=n*2*9 by omega]
    apply high.trans
    have e:=mul_le_mul_of_nonneg_left len (show (0:ℚ) ≤ t^18*t^(n*2*9) by dsimp [t];positivity)
    simpa only [mul_assoc] using e
  exact (not_lt_of_ge ((pow_le_pow_right₀ one big).trans end_)) cut

theorem dense_runs (bit:Bool) (rs:List ℕ) (pos:∀ r∈rs,0 < r)
    (big:417 ≤ rs.sum)
    (wide:2^rs.sum ≤ (mesh rs.sum (index bit rs)).b*(mesh rs.sum (index bit rs)).d):
    2*rs.sum < 9*rs.length:=by
  obtain ⟨l,r⟩:=endpoints rs bit
  rw [l,r] at wide
  have bound:2^rs.sum ≤ (den rs).1*(den rs).2:=by cases bit <;> simpa [Nat.mul_comm] using wide
  have prod:(2:ℚ)^rs.sum ≤ ((den rs).1:ℚ)*(den rs).2:=by exact_mod_cast bound
  have pp:0 ≤ size rs:=by unfold size;positivity
  have hp:0 ≤ ((den rs).2:ℚ):=by positivity
  have ord:((den rs).2:ℚ) ≤ (den rs).1:=by exact_mod_cast order rs pos
  apply number_of_runs big
  apply prod.trans (le_trans _ (pow_le_pow_left₀ pp (run_bound rs pos) 2))
  unfold size
  nlinarith only [sq_nonneg ((den rs).1:ℚ),sq_nonneg ((den rs).2:ℚ),
    mul_nonneg (sub_nonneg.mpr ord) hp]

theorem canonical_runs (n:ℕ) (big:417 ≤ 16+n) (bit:Bool) {rs:List ℕ}
    (positive:∀ r∈rs,0 < r) (len:rs.sum=16+n) (word:index bit rs=(path n).j):
    2*(16+n) < 9*rs.length:=by
  have b:=product_large n
  rw [(shape n).1] at b
  rw [←len] at b ⊢
  apply dense_runs bit rs positive (len ▸ big)
  rwa [word]

#print axioms dense_runs
#print axioms canonical_runs
end MinkowskiSeparation.RunGrowth

