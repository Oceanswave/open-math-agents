import SelectedStageCutoffs
import Mathlib.Analysis.SpecificLimits.Normed
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Filter TraceBracket
open scoped Topology
noncomputable section

theorem small_context_for_polynomial (P:ℕ) (A:ℝ) (ap:0<A):
    ∃B:ℕ,∀b ≥ B,∃j:ℕ,1000*(6*(j+1)+1) ≤ b ∧
        2/(4:ℝ)^j < 1/(A*(b:ℝ)^P):=by
  let M:ℕ:=20000
  have bigM:0<(M:ℝ):=by norm_num [M]
  let D:ℝ:=2*A*(2*(M:ℝ))^P
  have dp:0<D:=by dsimp [D];positivity
  have near:∀ᶠ j:ℕ in atTop,(j:ℝ)^P/(4:ℝ)^j<1/D:=
    (tendsto_pow_const_div_const_pow_of_one_lt P (by norm_num : (1:ℝ)<4)).eventually_lt_const (one_div_pos.mpr dp)
  obtain ⟨J,large⟩:=eventually_atTop.mp near
  refine ⟨M*(J+2),?_⟩
  intro b cap
  let j:=b/M
  have divj:M*j ≤ b:=Nat.mul_div_le b M
  have room:b < M*(j+1):=by
    have rem:=Nat.mod_lt b (by decide : 0<M)
    have eq:=Nat.mod_add_div b M
    rw [Nat.mul_add] ;dsimp [j];omega
  have jp:1 ≤ j:=by
    have t:=Nat.le_div_iff_mul_le (by decide : 0<M) |>.mpr (show (J+2)*M ≤ b by rw [Nat.mul_comm];exact cap)
    dsimp [j];omega
  have late:J ≤ j:=by apply (Nat.le_div_iff_mul_le (by decide : 0<M)).mpr;rw [Nat.mul_comm];exact (Nat.mul_le_mul_left M (by omega : J ≤ J+2)).trans cap
  have bpos:0<(b:ℝ):=by exact_mod_cast (by dsimp [M] at cap;omega : 0<b)
  have bj:(b:ℝ) ≤ (2*(M:ℝ))*(j:ℝ):=by
    exact_mod_cast (show b ≤ 2*M*j by dsimp [M] at room ⊢;omega)
  have pow_:=pow_le_pow_left₀ bpos.le bj P
  rw [mul_pow] at pow_
  have close:=large j late
  have up:0<(4:ℝ)^j:=by positivity
  have step:(j:ℝ)^P*D < (4:ℝ)^j:=by
    have k:=(div_lt_div_iff₀ up dp).mp close;simpa using k
  have total:2*(A*(b:ℝ)^P) < (4:ℝ)^j:=by
    calc 2*(A*(b:ℝ)^P) ≤ (2*A)*((2*M)^P*(j:ℝ)^P):=by
           rw [←mul_assoc];exact mul_le_mul_of_nonneg_left pow_ (by positivity)
         _ = (j:ℝ)^P*D:=by dsimp [D];ring
         _ < _:=step
  exact ⟨j,by dsimp [M] at divj;omega,(div_lt_div_iff₀ up (mul_pos ap (pow_pos bpos P))).mpr (by simpa using total)⟩

theorem long_birth_margin {a b:ℕ} {p q:ℝ} (big:100 ≤ b) (small:a ≤ b) (pp:0<p)
    (tiny:p < 1/(b:ℝ)^70) (det:1/5<(b:ℝ)*q+(a:ℝ)*p):
    1/(10*(b:ℝ))+2*((b:ℝ)^67+3)*p < q:=by
  have bpos:0<(b:ℝ):=by exact_mod_cast (by omega : 0<b)
  have one:1 ≤ (b:ℝ):=by exact_mod_cast (by omega : 1 ≤ b)
  have hundred:(100:ℝ) ≤ b:=by exact_mod_cast big
  have w:3 ≤ (b:ℝ)^67:=by
    have h: (b:ℝ)^1 ≤ (b:ℝ)^67:=pow_le_pow_right₀ one (by decide);rw [pow_one] at h;linarith
  have factor:100*(b:ℝ)*((b:ℝ)^67+3) ≤ (b:ℝ)^70:=by
    have ls:100*((b:ℝ)^67+3) ≤ 200*(b:ℝ)^67:=by linarith
    have hi:(200:ℝ) ≤ (b:ℝ)^2:=by nlinarith only [sq_nonneg ((b:ℝ)-100),hundred]
    calc 100*(b:ℝ)*((b:ℝ)^67+3) ≤ (b:ℝ)*(200*(b:ℝ)^67):=by nlinarith only [mul_le_mul_of_nonneg_left ls bpos.le]
         _ ≤ (b:ℝ)*((b:ℝ)^2*(b:ℝ)^67):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (by positivity)) bpos.le
         _ = (b:ℝ)^70:=by ring
  have pbound:= (lt_div_iff₀ (pow_pos bpos 70)).mp tiny
  have multi:=mul_le_mul_of_nonneg_right factor pp.le
  have a:(a:ℝ)*p ≤ (b:ℝ)*p:=mul_le_mul_of_nonneg_right (by exact_mod_cast small) pp.le
  have pospow:0 ≤ ((b:ℝ)^67)*((b:ℝ)*p):=by positivity
  have frac:1/(10*(b:ℝ))*(b:ℝ)=1/10:=by field_simp
  apply (mul_lt_mul_iff_left₀ bpos).mp
  nlinarith only [det,pbound,multi,a,pospow,frac,mul_pos bpos pp]

#print axioms small_context_for_polynomial
#print axioms long_birth_margin
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

