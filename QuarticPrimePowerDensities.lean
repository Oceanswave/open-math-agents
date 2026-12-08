import PrimitiveQuarticModulus
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology

noncomputable def divisibleRate (M:ℕ):ℝ:=primitiveResidueRate M (fun x y=>M∣x^4+y^4)

theorem power_divisible_rate {p:ℕ} (hp:p.Prime) (e:ℕ):
    divisibleRate (p^(e+1))=(rootNumber p (e+1):ℝ)/((p:ℝ)^e*(p+1)):=by
  unfold divisibleRate primitiveResidueRate
  rw [primitive_quartic_census _ (pow_pos hp.pos _),primitive_power_population hp,prime_power_root_number hp (by omega),Nat.totient_prime_pow hp (by omega)]
  have p1:1≤p:=hp.one_le
  have den:0<(p:ℝ)^2-1:=by have h:1<(p:ℝ)^2:=one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by decide);linarith
  have pos:0<(p:ℝ):=by exact_mod_cast hp.pos
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub p1,Nat.cast_sub (one_le_pow₀ p1),Nat.cast_one]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

theorem power_divisibility_limit {p:ℕ} (hp:p.Prime) (e:ℕ):
    Tendsto (conditionalFraction (fun x y=>p^(e+1)∣x^4+y^4)) atTop
      (𝓝 ((rootNumber p (e+1):ℝ)/((p:ℝ)^e*(p+1)))):=by
  have stable:Stable (p^(e+1)) (fun x y=>p^(e+1)∣x^4+y^4):=fun h j=>((h.pow 4).add (j.pow 4)).dvd_iff (dvd_refl _)
  exact power_divisible_rate hp e ▸ coprime_residue_equidistribution (pow_pos hp.pos _) stable

theorem population_mul {m n:ℕ} (mp:0 < m) (np:0 < n) (co:m.Coprime n):
    Nat.card (Census (m*n) (primitiveMod (m*n)))=Nat.card (Census m (primitiveMod m))*Nat.card (Census n (primitiveMod n)):=by
  have eq:primitiveMod (m*n)=(fun x y=>primitiveMod m x y ∧ primitiveMod n x y):=by
    funext x y
    apply propext;rw [primitive_mod_gcd,primitive_mod_gcd,primitive_mod_gcd,Nat.coprime_mul_iff_right]
  simpa only [eq] using census_mul mp np co (primitive_mod_stable m) (primitive_mod_stable n)

theorem divisible_rate_mul {m n:ℕ} (mp:0 < m) (np:0 < n) (co:m.Coprime n):
    divisibleRate (m*n)=divisibleRate m*divisibleRate n:=by
  unfold divisibleRate primitiveResidueRate
  rw [primitive_quartic_census _ (mul_pos mp np),primitive_quartic_census _ mp,primitive_quartic_census _ np,
    root_count_mul co,Nat.totient_mul co,population_mul mp np co]
  push_cast;ring

theorem divisible_rate_one:divisibleRate 1=1:=by
  have same:(fun x y=>primitiveMod 1 x y ∧ 1∣x^4+y^4)=primitiveMod 1:=by funext x y;simp
  unfold divisibleRate primitiveResidueRate;rw [same,div_self]
  exact_mod_cast (primitive_mod_nonempty (M:=1) (by decide)).ne'

theorem modulus_divisible_rate (M:ℕ) (mp:0 < M):
    divisibleRate M=∏p∈M.primeFactors,(rootNumber p (M.factorization p):ℝ)/((p:ℝ)^(M.factorization p-1)*(p+1)):=by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero=>omega
  | one=>simp [divisible_rate_one]
  | prime_pow p e hp ep=>
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ep.ne'
    rw [Nat.primeFactors_prime_pow (by omega) hp,prod_singleton,Nat.factorization_pow_self hp,power_divisible_rate hp]
    simp
  | coprime a b ha hb co ia ib=>
    rw [divisible_rate_mul (by omega) (by omega) co,ia (by omega),ib (by omega),Nat.primeFactors_mul (by omega) (by omega),prod_union co.disjoint_primeFactors]
    congr 1
    · apply prod_congr rfl
      intro p mem
      have no:¬p∣b:=fun dv=>Finset.disjoint_left.mp co.disjoint_primeFactors mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,dv,by omega⟩)
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero]
    · apply prod_congr rfl
      intro p mem
      have no:¬p∣a:=fun dv=>Finset.disjoint_left.mp co.disjoint_primeFactors (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,dv,by omega⟩) mem
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add]

#print axioms power_divisibility_limit
#print axioms modulus_divisible_rate
end PowerfulEuclid.EqualityCase

