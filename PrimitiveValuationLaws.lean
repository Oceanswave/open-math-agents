import QuarticPrimePowerDensities
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology

theorem conditional_difference {P Q:ℕ→ℕ→Prop} (sub:∀x y,Q x y→P x y) (H:ℕ):
    conditionalFraction (fun x y=>P x y ∧ ¬Q x y) H=conditionalFraction P H-conditionalFraction Q H:=by
  classical
  let S:=Census H (shiftedHit P)
  let R:=fun z:S=>Q (z.val.1.val+1) (z.val.2.val+1)
  let one:Subtype R ≃ Census H (shiftedHit Q):={
    toFun:=fun z=>⟨z.val.val,z.val.property.1,z.property⟩
    invFun:=fun z=>⟨⟨z.val,z.property.1,sub _ _ z.property.2⟩,z.property.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  let two:{z:S // ¬R z} ≃ Census H (shiftedHit (fun x y=>P x y ∧ ¬Q x y)):={
    toFun:=fun z=>⟨z.val.val,z.val.property.1,z.val.property.2,z.property⟩
    invFun:=fun z=>⟨⟨z.val,z.property.1,z.property.2.1⟩,z.property.2.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  have eq:=Nat.card_congr (Equiv.sumCompl R)
  rw [Nat.card_sum,Nat.card_congr one,Nat.card_congr two] at eq
  unfold conditionalFraction
  rw [←sub_div]
  congr 1
  exact_mod_cast (show (Nat.card (Census H (shiftedHit (fun x y=>P x y ∧ ¬Q x y))):ℤ)=
    (Nat.card S:ℤ)-Nat.card (Census H (shiftedHit Q)) by omega)

theorem modulus_divisibility_limit (M:ℕ) (mp:0 < M):
    Tendsto (conditionalFraction (fun x y=>M∣x^4+y^4)) atTop
      (𝓝 (∏p∈M.primeFactors,(rootNumber p (M.factorization p):ℝ)/((p:ℝ)^(M.factorization p-1)*(p+1)))):=by
  have stable:Stable M (fun x y=>M∣x^4+y^4):=fun h j=>((h.pow 4).add (j.pow 4)).dvd_iff (dvd_refl M)
  exact modulus_divisible_rate M mp ▸ coprime_residue_equidistribution mp stable

theorem coprime_valuation_limit {p:ℕ} (hp:p.Prime) (e:ℕ):
    Tendsto (conditionalFraction (depthIs p (e+1))) atTop
      (𝓝 ((rootNumber p (e+1):ℝ)/((p:ℝ)^e*(p+1))-(rootNumber p (e+2):ℝ)/((p:ℝ)^(e+1)*(p+1)))):=by
  have eq:conditionalFraction (depthIs p (e+1))=fun H=>conditionalFraction (fun x y=>p^(e+1)∣x^4+y^4) H-
      conditionalFraction (fun x y=>p^(e+2)∣x^4+y^4) H:=by
    funext H;exact conditional_difference (fun _ _ h=>(pow_dvd_pow p (by omega : e+1≤e+2)).trans h) H
  rw [eq]
  exact (power_divisibility_limit hp e).sub (power_divisibility_limit hp (e+1))

theorem coprime_split_valuation {p:ℕ} (hp:p.Prime) (res:p%8=1) (e:ℕ):
    Tendsto (conditionalFraction (depthIs p (e+1))) atTop
      (𝓝 (4*((p:ℝ)-1)/((p:ℝ)^(e+1)*(p+1)))):=by
  have ne:p≠2:=by omega
  have pos:0 < (p:ℝ):=by exact_mod_cast hp.pos
  have eq:(rootNumber p (e+1):ℝ)/((p:ℝ)^e*(p+1))-(rootNumber p (e+2):ℝ)/((p:ℝ)^(e+1)*(p+1))=
      4*((p:ℝ)-1)/((p:ℝ)^(e+1)*(p+1)):=by
    simp only [rootNumber,if_neg ne,if_pos res,Nat.cast_ofNat,pow_succ (p:ℝ) e]
    field_simp [pos.ne',show (p:ℝ)+1≠0 by positivity]
    <;> ring
  exact eq ▸ coprime_valuation_limit hp e

#print axioms conditional_difference
#print axioms modulus_divisibility_limit
#print axioms coprime_valuation_limit
#print axioms coprime_split_valuation
end PowerfulEuclid.EqualityCase

