import PeriodicQuarticBoxLaw
namespace PowerfulEuclid.EqualityCase
open Polynomial Finset Filter
open scoped Polynomial Topology

theorem prime_pattern_limit (s:List (ℕ × Bool)) (nd:(s.map Prod.fst).Nodup) (hs:∀p∈s.map Prod.fst,splitPrime p):
    Tendsto (pairFraction (matchesPattern s)) atTop
      (𝓝 (((s.map (fun v=>taggedCount v.1 v.2)).prod:ℝ)/(sieveMod (s.map Prod.fst):ℝ)^2)):=by
  have lim:=periodic_box_limit (sieveMod_pos hs) (pattern_stable s)
  unfold pairFraction at lim ⊢
  rwa [pattern_count s nd hs] at lim

noncomputable def countPolynomial (s:List ℕ):ℕ[X]:=
  (s.map (fun p=> (localGood p:ℕ[X])+(hitMass p:ℕ[X])*X)).prod

theorem prime_census_coeff (s:List ℕ) (nd:s.Nodup) (hs:∀p∈s,splitPrime p) (k:ℕ):
    Nat.card (Census (sieveMod s) (fun x y=>hitSum s x y=k))=(countPolynomial s).coeff k:=by
  classical
  let M:=sieveMod s
  let P:=fun z:Fin M × Fin M=>hitSum s z.1.val z.2.val=k
  have eq:=congrArg (fun p:ℕ[X]=>p.coeff k) (generating_product s nd hs (X:ℕ[X]))
  change (∑z:Fin M × Fin M,(X:ℕ[X])^(hitSum s z.1.val z.2.val)).coeff k=(countPolynomial s).coeff k at eq
  rw [finsetSum_coeff] at eq
  simp_rw [coeff_X_pow] at eq
  change Nat.card (Subtype P)=_
  rw [←eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [P,Finset.sum_boole,eq_comm]

theorem prime_count_box_limit (s:List ℕ) (nd:s.Nodup) (hs:∀p∈s,splitPrime p) (k:ℕ):
    Tendsto (pairFraction (fun x y=>hitSum s x y=k)) atTop
      (𝓝 ((((countPolynomial s).coeff k:ℕ):ℝ)/(sieveMod s:ℝ)^2)):=by
  have stable:Stable (sieveMod s) (fun x y=>hitSum s x y=k):=by
    intro x y u v h j
    change (hitSum s x y=k ↔ hitSum s u v=k)
    rw [hits_mod s h j]
  have lim:=periodic_box_limit (sieveMod_pos hs) stable
  unfold pairFraction at lim ⊢
  rwa [prime_census_coeff s nd hs k] at lim
#print axioms prime_pattern_limit
#print axioms prime_census_coeff
#print axioms prime_count_box_limit
end PowerfulEuclid.EqualityCase

