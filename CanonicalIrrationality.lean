import SignedHeightBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.DiophantineApproximation.Basic
/-! Gayfulin and Shulga proved irrationality exponent two for the extremal lower
fixed points. Here the point is selected directly by integer sign bisection. -/
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set Filter

private theorem log_dominated {ε:ℝ} (pos:0<ε) :
    ∃ Q:ℕ,2 ≤ Q ∧ ∀ q≥Q,let e:=Nat.log 2 q+1
      ((17+2*e+Nat.log 2 (e+1):ℕ):ℝ) ≤ (q:ℝ)^ε:=by
  let z:ℝ:=2^ε
  have zp:1<z:=Real.one_lt_rpow (by norm_num) pos
  have asym:=isLittleO_coe_const_pow_of_one_lt (R:=ℝ) zp
  obtain ⟨N,threshold⟩:=eventually_atTop.mp (asym.bound (show (0:ℝ)<1/24 by norm_num))
  have minQ:2 ≤ 2^(N+1):=by
    rw [pow_succ]
    have h:0<(2:ℕ)^N:=by positivity
    omega
  refine ⟨2^(N+1),minQ,?_⟩
  intro q big
  let L:=Nat.log 2 q
  have le:N+1 ≤ L:=Nat.le_log_of_pow_le (by decide) big
  have qpos:0<q:=(show 0<(2:ℕ)^(N+1) by positivity).trans_le big
  have zpow:0 ≤ z^L:=pow_nonneg (zero_le_one.trans zp.le) _
  have linear:=threshold L (by omega)
  change ‖(L:ℝ)‖ ≤ 1/24*‖z^L‖ at linear
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg zpow] at linear
  have size:17+2*(L+1)+Nat.log 2 (L+1+1) ≤ 24*L:=by have h:=Nat.log_le_self 2 (L+1+1);omega
  have b:(2:ℝ)^L ≤ q:=by exact_mod_cast Nat.pow_log_le_self 2 qpos.ne'
  have top:z^L ≤ (q:ℝ)^ε:=by
    have h:=Real.rpow_le_rpow (by positivity) b pos.le
    convert h using 1
    dsimp [z]
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_natCast (2^ε),
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)];ring_nf
  apply le_trans (by exact_mod_cast size : ((17+2*(L+1)+Nat.log 2 (L+1+1):ℕ):ℝ) ≤ 24*(L:ℝ))
  exact (show 24*(L:ℝ) ≤ z^L by linarith).trans top

theorem irrationality_two {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n:ℕ,x∈bracket n) :
    {r:ℚ | |x-(r:ℝ)| < 1/(r.den:ℝ)^2}.Infinite ∧
    ∀ ε:ℝ,0<ε → ∃ Q:ℕ,∀ r:ℚ,Q ≤ r.den → 1/(r.den:ℝ)^(2+ε) ≤ |x-(r:ℝ)|:=by
  have seeded:=seed 0 (hx 0)
  have inside:=unit seeded
  refine ⟨Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational (Orbit.left_irrational hf inside fx),?_⟩
  intro ε ep
  obtain ⟨Q,two,limit⟩:=log_dominated ep
  refine ⟨Q,?_⟩
  intro r rq
  let q:=r.den
  let e:=Nat.log 2 q+1
  have qp:0<q:=r.den_pos
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have hq:2 ≤ (q:ℝ):=by exact_mod_cast (two.trans rq)
  by_cases pos:0 ≤ r.num
  · have coe:(r:ℝ)=((r.num.toNat:ℕ):ℝ)/q:=by
      rw [Rat.cast_def]
      have eq:((r.num.toNat:ℕ):ℝ)=(r.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg pos
      rw [eq]
    have gap:=canonical_separation hf fx hx r.num.toNat q e qp (Nat.lt_pow_succ_log_self (by decide) _)
    rw [coe]
    apply le_trans _ gap
    apply one_div_le_one_div_of_le (by positivity)
    change _ ≤ (q:ℝ)^(2+ε)
    rw [Real.rpow_add qr,Real.rpow_two,mul_comm ((17+2*e+Nat.log 2 (e+1):ℕ):ℝ)]
    exact mul_le_mul_of_nonneg_left (limit q rq) (by positivity)
  · have neg:(r:ℝ)<0:=by
      rw [Rat.cast_def];exact div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge pos) qr
    have win:=mem_cell.mp seeded
    norm_num [Located] at win
    have xlow:1/4 ≤ x:=by linarith only [win.1]
    have bound:(4:ℝ) ≤ (q:ℝ)^(2+ε):=calc
      _ ≤ (q:ℝ)^2:=by nlinarith only [sq_nonneg ((q:ℝ)-2),hq]
      _ = (q:ℝ)^(2:ℝ):=(Real.rpow_two _).symm
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have frac:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) bound
    exact frac.trans (xlow.trans (by linarith only [le_abs_self (x-(r:ℝ)),neg]))
#print axioms irrationality_two
end MinkowskiSeparation.Bisection

