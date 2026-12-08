import SquarefreeDensityError
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.EulerProduct.Basic
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology
noncomputable section

def primitivePartial (B:ℕ):ℝ:=∏p∈B.primesLE,(1-1/(p:ℝ)^2)

theorem primitive_partial_limit:Tendsto primitivePartial atTop (𝓝 (6/Real.pi^2)):=by
  let f:ℕ→*₀ℝ:={
    toFun:=fun n=>1/(n:ℝ)^2
    map_zero':=by norm_num
    map_one':=by norm_num
    map_mul':=fun x y=>by push_cast;rw [mul_pow];ring }
  have sum_:HasSum (fun n:ℕ=>f n) (Real.pi^2/6):=hasSum_zeta_two
  have nn (n:ℕ):0 ≤ f n:=by change 0 ≤ 1/(n:ℝ)^2;positivity
  have ns:Summable (fun n:ℕ=>‖f n‖):=by simpa only [Real.norm_eq_abs,abs_of_nonneg (nn _)] using sum_.summable
  have limit:=EulerProduct.eulerProduct_completely_multiplicative ns
  rw [sum_.tsum_eq] at limit
  have shifted:=limit.comp (tendsto_add_atTop_nat 1)
  have inv:=shifted.inv₀ (by positivity : Real.pi^2/6≠0)
  have fval (n:ℕ):f n=1/(n:ℝ)^2:=rfl
  unfold primitivePartial
  simpa only [fval,Function.comp_def,primitivePartial,Nat.primesLE,←Finset.prod_inv_distrib,inv_inv,inv_div] using inv

theorem bare_primitive_fraction (ps:List ℕ) (prime:∀p∈ps,p.Prime):
    ((filterProduct (bare ps):ℕ):ℝ)/(sieveMod ps:ℝ)^2=(ps.map fun p:ℕ=>(1-1/(p:ℝ)^2)).prod:=by
  induction ps with
  | nil=>simp [filterProduct,bare,sieveMod]
  | cons p s ih=>
    have hp:=prime _ List.mem_cons_self
    have hs:∀q∈s,q.Prime:=fun q m=>prime q (List.mem_cons_of_mem _ m)
    have pos:0<(p:ℝ):=by exact_mod_cast hp.pos
    have lt_:p^2 ≤ p^4:=Nat.pow_le_pow_right hp.pos (by decide)
    have factor:(unitMass p:ℝ)/((p:ℝ)^2)^2=1-1/(p:ℝ)^2:=by
      simp only [unitMass,Nat.cast_sub lt_,Nat.cast_pow];field_simp
    change (((unitMass p*filterProduct (bare s):ℕ):ℝ))/(((p^2*sieveMod s:ℕ):ℝ))^2=_
    push_cast
    rw [mul_pow,←div_mul_div_comm,factor,ih hs]
    rfl

theorem primitive_truncation_limit (B:ℕ):
    Tendsto (pairFraction (posShift (truncatedPrimitive B))) atTop (𝓝 (primitivePartial B)):=by
  let s:=B.primesLE.toList
  have prime:∀p∈s,p.Prime:=fun p h=>(Nat.mem_primesLE.mp (mem_toList.mp h)).2
  have no (p:ℕ) (b:Bool) (h:(p,some b)∈bare s):splitPrime p:=by
    obtain ⟨q,_,e⟩:=List.mem_map.mp h
    cases (congrArg Prod.snd e)
  have stable:=positive_clean_limit (bare s) (by rw [bare_keys];exact B.primesLE.nodup_toList)
    (by rw [bare_keys];exact prime) no
  rw [bare_keys] at stable
  change Tendsto _ _ (𝓝 ((filterProduct (bare s):ℝ)/(sieveMod s:ℝ)^2)) at stable
  rw [bare_primitive_fraction _ prime] at stable
  have eq:cleanPattern (bare s)=truncatedPrimitive B:=by
    funext x y
    apply propext
    rw [bare_clean]
    exact ⟨fun h p hp small=>h _ (mem_toList.mpr (Nat.mem_primesLE.mpr ⟨small,hp⟩)),
      fun h p m=>h p (prime _ m) (Nat.mem_primesLE.mp (mem_toList.mp m)).1⟩
  simpa only [s,Finset.prod_map_toList,primitivePartial,eq] using stable

#print axioms primitive_partial_limit
#print axioms primitive_truncation_limit
end
end PowerfulEuclid.EqualityCase

