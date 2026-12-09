import Mathlib
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction WeierstrassCurve

theorem local_multiplicative (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K):
    IsMultiplicative (W.localEulerFactor R):=by
  let q:=Nat.card (IsLocalRing.ResidueField R)
  let P:=W.localPowerSeries R
  have h:P.constantCoeff=1:=by simp [P,localPowerSeries]
  change IsMultiplicative (ofPowerSeries q P)
  by_cases big:1<q
  · letI:Finite (IsLocalRing.ResidueField R):=Nat.finite_of_card_ne_zero (by change q≠0;omega)
    letI:=Fintype.ofFinite (IsLocalRing.ResidueField R)
    have prime:IsPrimePow q:=by simpa [q,Nat.card_eq_fintype_card] using FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact isMultiplicative_ofPowerSeries_of_isPrimePow q prime P h
  · have eq:ofPowerSeries q P=1:=by
      ext n
      simp [ofPowerSeries,big,h]
    rw [eq];exact isMultiplicative_one

theorem curve_multiplicative {K:Type*} [Field K] [NumberField K] (W:WeierstrassCurve K):
    IsMultiplicative W.LFunction:=by
  apply isMultiplicative_eulerProduct
  intro place
  exact local_multiplicative _ _

theorem prime_powers_suffice {A:ArithmeticFunction ℤ} (multi:IsMultiplicative A) (k:ℕ)
    (bound:∀p e:ℕ,p.Prime → 0<e → ‖(A (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^k) (n:ℕ):
    ‖(A n:ℂ)‖≤(n:ℝ)^k:=by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e prime pos=>exact bound p e prime pos
  | zero=>simp
  | one=>simp [multi.map_one]
  | coprime a b ha hb ab L R=>
    rw [multi.map_mul_of_coprime ab,Int.cast_mul,norm_mul,Nat.cast_mul,mul_pow]
    exact mul_le_mul L R (norm_nonneg _) (by positivity)

theorem normalized_bound {K:Type*} [Field K] [NumberField K] (W:WeierstrassCurve K) (k:ℕ)
    (bound:∀p e:ℕ,p.Prime → 0<e → ‖(W.LFunction (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^k):
    ∀n:ℕ,0<n → ‖(W.LFunction n:ℂ)/(n:ℂ)‖≤(n:ℝ)^k:=by
  intro n hn
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast hn : 1≤(n:ℝ))).trans (prime_powers_suffice (curve_multiplicative W) k bound n)
#print axioms local_multiplicative
#print axioms curve_multiplicative
#print axioms prime_powers_suffice
#print axioms normalized_bound
end PowerfulEuclid.CoefficientGrowth

