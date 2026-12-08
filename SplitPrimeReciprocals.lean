import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
namespace PowerfulEuclid.EqualityCase
open Filter Set ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology
def splitPrime (n:ℕ):Prop:=n.Prime ∧ (n:ZMod 8)=1
instance (n:ℕ):Decidable (splitPrime n):=inferInstanceAs (Decidable (n.Prime ∧ (n:ZMod 8)=1))
noncomputable def reciprocalTerm (n:ℕ):ℝ:=if splitPrime n then 1/(n:ℝ) else 0
private noncomputable def nonprimeTerm (n:ℕ):ℝ:=(if n.Prime then 0 else residueClass (1:ZMod 8) n)/n
private noncomputable def abel (u:ℝ) (n:ℕ):ℝ:=u*(residueClass (1:ZMod 8) n/(n:ℝ)^(1+u))

private theorem scaled_log {p u:ℝ} (pp:0<p) (up:0≤u):
    u*(Real.log p/p^(1+u))≤1/p:=by
  have ep:u*Real.log p≤p^u:=by
    rw [Real.rpow_def_of_pos pp]
    linarith only [Real.add_one_le_exp (Real.log p*u),mul_comm u (Real.log p)]
  rw [Real.rpow_add pp,Real.rpow_one,←mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos pp (Real.rpow_pos_of_pos pp _)) pp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right ep pp.le]

private theorem abel_bound {u:ℝ} (up:0<u) (us:u≤1) (n:ℕ):
    ‖abel u n‖≤reciprocalTerm n+nonprimeTerm n:=by
  have nn:0≤abel u n:=mul_nonneg up.le (div_nonneg (residueClass_nonneg _ _) (Real.rpow_nonneg (by positivity) _))
  rw [Real.norm_eq_abs,abs_of_nonneg nn]
  by_cases prime:n.Prime
  · by_cases eq:(n:ZMod 8)=1
    · have val:residueClass (1:ZMod 8) n=Real.log n:=by simp [residueClass,eq,vonMangoldt_apply_prime prime]
      simpa [abel,reciprocalTerm,nonprimeTerm,splitPrime,prime,eq,val,vonMangoldt_apply_prime prime] using scaled_log (by exact_mod_cast prime.pos : (0:ℝ)<n) up.le
    · simp [abel,reciprocalTerm,nonprimeTerm,splitPrime,prime,eq,residueClass]
  · by_cases nz:n=0
    · subst n;simp [abel,reciprocalTerm,nonprimeTerm,splitPrime,residueClass_apply_zero]
    · have one:(1:ℝ)≤n:=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr nz)
      have den:(n:ℝ)≤(n:ℝ)^(1+u):=by
        simpa using Real.rpow_le_rpow_of_exponent_le one (show (1:ℝ)≤1+u by linarith)
      simp only [reciprocalTerm,splitPrime,prime,false_and,if_false,nonprimeTerm,zero_add,abel]
      calc
        _ ≤ 1*(residueClass (1:ZMod 8) n/(n:ℝ)^(1+u)):=mul_le_mul_of_nonneg_right us (by positivity [residueClass_nonneg (1:ZMod 8) n])
        _ ≤ _:=by rw [one_mul];exact div_le_div_of_nonneg_left (residueClass_nonneg _ _) (by linarith) den

theorem split_reciprocals_diverge:¬Summable reciprocalTerm:=by
  intro H
  have major:=H.add (summable_residueClass_non_primes_div (1:ZMod 8))
  have point (n:ℕ):Tendsto (fun u:ℝ=>abel u n) (𝓝[>] 0) (𝓝 0):=by
    by_cases nz:n=0
    · subst n;simp [abel,residueClass_apply_zero]
    · have pp:(0:ℝ)<n:=by exact_mod_cast Nat.pos_of_ne_zero nz
      have cont:ContinuousAt (fun u:ℝ=>u*(residueClass (1:ZMod 8) n/(n:ℝ)^(1+u))) 0:=by
        fun_prop (disch:=positivity)
      simpa [abel] using cont.continuousWithinAt.tendsto (s:=Ioi 0)
  have eventual:∀ᶠ u:ℝ in 𝓝[>] 0,∀n:ℕ,‖abel u n‖≤reciprocalTerm n+nonprimeTerm n:=by
    filter_upwards [self_mem_nhdsWithin,show ∀ᶠ u:ℝ in 𝓝[>] 0,u<1 from (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with u hu small
    exact abel_bound hu small.le
  have lim:Tendsto (fun u:ℝ=>∑' n,abel u n) (𝓝[>] 0) (𝓝 0):=by
    simpa using tendsto_tsum_of_dominated_convergence (bound:=fun n=>reciprocalTerm n+nonprimeTerm n) major point eventual
  obtain ⟨C,hC⟩:=LSeries_residueClass_lower_bound (q:=8) (a:=1) isUnit_one
  have idlim:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small:Tendsto (fun u:ℝ=>C*u) (𝓝[>] 0) (𝓝 0):=by simpa using (tendsto_const_nhds (x:=C)).mul idlim
  have bound:∀ᶠ u:ℝ in 𝓝[>] 0,((8:ℕ).totient:ℝ)⁻¹≤(∑' n,abel u n)+C*u:=by
    filter_upwards [self_mem_nhdsWithin,show ∀ᶠ u:ℝ in 𝓝[>] 0,u<1 from (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with u hu us
    change 0<u at hu
    have rel:=mul_le_mul_of_nonneg_left (hC (x:=1+u) ⟨by linarith,by linarith⟩) hu.le
    simp only [abel,tsum_mul_left,show 1+u-1=u by ring]
    rw [show 1+u-1=u by ring,mul_sub,show u*(((8:ℕ).totient:ℝ)⁻¹/u)=((8:ℕ).totient:ℝ)⁻¹ by field_simp] at rel
    linarith only [rel]
  have bad:=le_of_tendsto_of_tendsto tendsto_const_nhds (lim.add small) bound
  norm_num [show (8:ℕ).totient=4 by decide] at bad
#print axioms split_reciprocals_diverge
end PowerfulEuclid.EqualityCase

