import OrdinaryFrickeValue
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset Filter Topology Real PowerfulEuclid.TwistSymbols PowerfulEuclid.RadialLimits

theorem geometric_cut_bound {a:ℕ→ℂ} {r:ℝ} (lo:0≤r) (hi:r<1)
    (cap:∀n:ℕ,‖a n‖≤r^n) (N:ℕ):
    ‖(∑'n,a n)-∑n∈range N,a n‖≤r^N/(1-r):=by
  have G:=summable_geometric_of_lt_one lo hi
  have A:Summable a:=G.of_norm_bounded cap
  have M:Summable (fun n:ℕ=>r^n*r^N):=G.mul_right _
  have B (n:ℕ):‖a (n+N)‖≤r^n*r^N:=by rw [←pow_add];exact cap _
  have S:Summable (fun n:ℕ=>a (n+N)):=M.of_norm_bounded B
  have R:=A.sum_add_tsum_nat_add N
  rw [←R,add_sub_cancel_left]
  calc
    _ ≤ ∑'n:ℕ,‖a (n+N)‖:=norm_tsum_le_tsum_norm S.norm
    _ ≤ ∑'n:ℕ,r^n*r^N:=S.norm.tsum_le_tsum B M
    _ = _:=by rw [tsum_mul_right,tsum_geometric_of_lt_one lo hi];ring

theorem twisted_coeff_bound (b n:ℕ):‖(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n‖≤1:=by
  have J:‖(jacobiSym (n:ℤ) b:ℂ)‖≤1:=by
    rcases jacobiSym.trichotomy (n:ℤ) b with e|e|e <;> rw [e] <;> norm_num
  have S:‖seriesTerm n‖≤1:=by
    by_cases z:n=0
    · simp [z,seriesTerm]
    · rw [seriesTerm,norm_div,Complex.norm_natCast]
      exact (div_le_one (by positivity)).mpr (linear_growth n)
  rw [norm_mul]
  simpa using mul_le_mul J S (norm_nonneg _) (by norm_num : (0:ℝ)≤1)

noncomputable def centralTerm (b n:ℕ):ℂ:=(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n*
  (Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ)

theorem accelerated_cut_bound {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) (N:ℕ):
    let r:=Real.exp (-(Real.pi/(4*b)))
    ‖radialValue (jacChar b)-2*∑n∈range N,centralTerm b n‖≤2*r^N/(1-r):=by
  let r:=Real.exp (-(Real.pi/(4*b)))
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have lo:0≤r:=(exp_pos _).le
  have hi:r<1:=by dsimp [r];rw [Real.exp_lt_one_iff,neg_lt_zero];positivity
  have bound (n:ℕ):‖centralTerm b n‖≤r^n:=by
    have E:Real.exp (-(Real.pi/(4*b))*(n:ℝ))=r^n:=by rw [mul_comm,Real.exp_nat_mul]
    rw [centralTerm,norm_mul,Complex.norm_real,E,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lo n)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (twisted_coeff_bound b n) (pow_nonneg lo n)
  have id:radialValue (jacChar b)=2*∑'n,centralTerm b n:=by
    rw [accelerated_twist_radial_value eq sq h t H T]
    congr 1
    apply tsum_congr;intro n
    simp [centralTerm,twistScale,heatCoeff,seriesTerm,jacChar_nat,mul_assoc]
  rw [id,←mul_sub,norm_mul]
  have D:=geometric_cut_bound lo hi bound N
  norm_num only [Complex.norm_ofNat]
  change 2*‖_‖≤2*r^N/(1-r)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left D (by norm_num)
#print axioms geometric_cut_bound
#print axioms accelerated_cut_bound
end PowerfulEuclid.CoefficientGrowth.GaussianShells
