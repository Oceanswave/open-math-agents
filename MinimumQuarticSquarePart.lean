import PrescribedQuarticSquarePart
open private PowerfulEuclid.EqualityCase.prime73993169 PowerfulEuclid.EqualityCase.prime338837713 from MinimumRepresentation
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology
noncomputable section

theorem profile_primes:profileModulus.primeFactors={17,73993169,338837713}:=by
  have a:Nat.Prime 17:=by decide
  have b:=PowerfulEuclid.EqualityCase.prime73993169
  have c:=PowerfulEuclid.EqualityCase.prime338837713
  rw [profileModulus,Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) a,Nat.primeFactors_prime_pow (by decide) b,Nat.primeFactors_prime_pow (by decide) c]
  ext q;simp [or_assoc]

theorem prescribed_minimum_density:
    Tendsto (conditionalFraction (offSquareCondition profileModulus profile)) atTop
      (𝓝 ((3209174495840206848/171935246120855614605921930848232254851171468510689031)*quarticSquarefreeDensity)):=by
  have per:Stable profileModulus profile:=stable_and (stable_and (depth_stable 17 3) (depth_stable 73993169 2)) (depth_stable 338837713 2)
  have h:=prescribed_squarepart_density (by decide : 0 < profileModulus) per
  rw [minimum_primitive_profile_rate,localAvoidance,profile_primes] at h
  norm_num [squareLocalFactor] at h
  convert h using 2 <;> ring

private theorem exact_in_product {p e m t N:ℕ} (hp:p.Prime) (ep:e≠0) (h:p^e∣m) (no:¬p^(e+1)∣m)
    (co:m.Coprime t) (eq:N=m*t):p^e∣N ∧ ¬p^(e+1)∣N:=by
  have pm:p∣m:=(dvd_pow (dvd_refl p) ep).trans h
  have away:¬p∣t:=fun pt=>hp.not_dvd_one (co ▸ Nat.dvd_gcd pm pt)
  have cp:Nat.Coprime (p^(e+1)) t:=(hp.coprime_iff_not_dvd.mpr away).pow_left _
  rw [eq]
  exact ⟨h.trans (dvd_mul_right _ _),fun dv=>no (cp.dvd_mul_right.mp dv)⟩

theorem minimum_squarepart_iff (x y:ℕ):offSquareCondition profileModulus profile x y ↔
    ∃t:ℕ,x^4+y^4=minimum*t ∧ minimum.Coprime t ∧ Squarefree t:=by
  let N:=x^4+y^4
  have fac:minimum=17^3*73993169^2*338837713^2:=by decide
  have P0:Nat.Prime 17:=by decide
  have P1:=PowerfulEuclid.EqualityCase.prime73993169
  have P2:=PowerfulEuclid.EqualityCase.prime338837713
  have keys (p:ℕ) (hp:p.Prime):p∣profileModulus ↔ p=17 ∨ p=73993169 ∨ p=338837713:=by
    rw [←show p∈profileModulus.primeFactors ↔ p∣profileModulus from
      ⟨Nat.dvd_of_mem_primeFactors,fun d=>Nat.mem_primeFactors.mpr ⟨hp,d,by decide⟩⟩,profile_primes]
    simp
  constructor
  · rintro ⟨⟨⟨A,B⟩,C⟩,outside⟩
    have both:17^3*73993169^2∣N:=(show Nat.Coprime (17^3) (73993169^2) by decide).mul_dvd_of_dvd_of_dvd A.1 B.1
    have all_:minimum∣N:=fac ▸ (show Nat.Coprime (17^3*73993169^2) (338837713^2) by decide).mul_dvd_of_dvd_of_dvd both C.1
    obtain ⟨t,eq⟩:=all_
    have excl {p e:ℕ} (here:p^e∣minimum) (max_:¬p^(e+1)∣N):¬p∣t:=by
      intro pt;apply max_;rw [eq,pow_succ];exact Nat.mul_dvd_mul here pt
    have no17:=excl (by decide : 17^3∣minimum) A.2
    have no73:=excl (by decide : 73993169^2∣minimum) B.2
    have no33:=excl (by decide : 338837713^2∣minimum) C.2
    have out (p:ℕ) (hp:p.Prime) (pt:p∣t):¬p∣profileModulus:=by
      intro div
      rcases (keys p hp).mp div with rfl|rfl|rfl
      · exact no17 pt
      · exact no73 pt
      · exact no33 pt
    have md:minimum∣profileModulus:=by decide
    refine ⟨t,eq,Nat.coprime_of_dvd (fun p hp pm pt=>out p hp pt (pm.trans md)),Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
    intro p hp sq_
    have pt:p∣t:=(dvd_mul_right p p).trans sq_
    apply outside p hp (out p hp pt)
    change p^2∣N
    rw [eq,sq];exact sq_.trans (dvd_mul_left t minimum)
  · rintro ⟨t,eq,co,sf⟩
    refine ⟨⟨⟨exact_in_product P0 (by decide) (by decide) (by decide) co eq,exact_in_product P1 (by decide) (by decide) (by decide) co eq⟩,
      exact_in_product P2 (by decide) (by decide) (by decide) co eq⟩,?_⟩
    intro p hp out div
    have away:¬p∣minimum:=fun pm=>out (pm.trans (by decide : minimum∣profileModulus))
    have cp:Nat.Coprime (p^2) minimum:=(hp.coprime_iff_not_dvd.mpr away).pow_left _
    change p^2∣x^4+y^4 at div
    rw [eq] at div
    exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (by simpa only [sq] using cp.dvd_mul_left.mp div)

#print axioms prescribed_minimum_density
#print axioms minimum_squarepart_iff
end
end PowerfulEuclid.EqualityCase

