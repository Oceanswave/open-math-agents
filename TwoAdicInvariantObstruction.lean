import OddPrimeCurveCoefficients
import Mathlib.NumberTheory.Padics.RingHoms
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

private def reduceTwo:ZMod 16 →+* ZMod 2:=ZMod.castHom (by decide : 2∣16) _
private theorem first_zero (W:WeierstrassCurve (ZMod 2)) (h:W.c₆=0):W.a₁=0:=by
  obtain ⟨a,b,c,d,e⟩:=W
  exact (show ∀a b c d e:ZMod 2,(⟨a,b,c,d,e⟩:WeierstrassCurve _).c₆=0 → a=0 by decide +kernel) a b c d e h

private theorem bad_pair (W:WeierstrassCurve (ZMod 2)) (a:W.a₁=0) (c:W.a₃=0):W.Δ=0 ∧ W.c₄=0:=by
  obtain ⟨i,j,k,l,m⟩:=W
  change i=0 at a;change k=0 at c
  subst i;subst k
  exact (show ∀b d e:ZMod 2,(⟨0,b,0,d,e⟩:WeierstrassCurve _).Δ=0 ∧ (⟨0,b,0,d,e⟩:WeierstrassCurve _).c₄=0 by decide +kernel) j l m

theorem singular_mod_sixteen (W:WeierstrassCurve (ZMod 16)) (h:W.c₆=0):¬IsUnit W.Δ ∧ ¬IsUnit W.c₄:=by
  let U:=W.map reduceTwo
  have z:U.c₆=0:=by simp [U,map_c₆,h]
  have a:=first_zero U z
  change reduceTwo W.a₁=0 at a
  have lift:∀x:ZMod 16,reduceTwo x=0 → ∃s:ZMod 16,x=2*s:=by decide +kernel
  obtain ⟨s,hs⟩:=lift W.a₁ a
  have eq:W.c₆=8*W.a₃^2:=by
    simp only [c₆,b₂,b₄,b₆,hs]
    ring_nf
    simp only [show (288:ZMod 16)=0 by decide,show (192:ZMod 16)=0 by decide,show (64:ZMod 16)=0 by decide,show (864:ZMod 16)=0 by decide,show (216:ZMod 16)= -8 by decide]
    ring
  rw [eq] at h
  have c:reduceTwo W.a₃=0:=(show ∀x:ZMod 16,8*x^2=0 → reduceTwo x=0 by decide +kernel) _ h
  obtain ⟨d,f⟩:=bad_pair U a c
  rw [show U=W.map reduceTwo from rfl,map_Δ] at d
  rw [show U=W.map reduceTwo from rfl,map_c₄] at f
  exact ⟨fun unit=>(unit.map reduceTwo).ne_zero d,fun unit=>(unit.map reduceTwo).ne_zero f⟩

theorem two_adic_additive (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K] (g:R →+* ZMod 16):
    ((baseCurve K).minimal R).HasAdditiveReduction R:=by
  let S:=(baseCurve K).minimal R
  let W:=integralModel R S
  have zero:(baseCurve K).c₆=0:=by simp [baseCurve,c₆,b₂,b₄,b₆]
  have Z:S.c₆=0:=by unfold S minimal;rw [variableChange_c₆,zero,mul_zero]
  have Zw:W.c₆=0:=by
    apply IsFractionRing.injective R K
    rw [map_zero,integralModel_c₆_eq,Z]
  have bad:=singular_mod_sixteen (W.map g) (by rw [map_c₆,Zw,map_zero])
  rw [map_Δ,map_c₄] at bad
  have nonD:¬IsUnit W.Δ:=fun u=>bad.1 (u.map g)
  have non4:¬IsUnit W.c₄:=fun u=>bad.2 (u.map g)
  change HasAdditiveReduction R S
  refine ⟨?_,?_⟩
  · rw [←integralModel_Δ_eq R S,valuation_lt_one_iff_mem]
    exact by_contra fun nm=>nonD (IsLocalRing.notMem_maximalIdeal.mp nm)
  · rw [←integralModel_c₄_eq R S,valuation_lt_one_iff_mem]
    exact by_contra fun nm=>non4 (IsLocalRing.notMem_maximalIdeal.mp nm)
#print axioms singular_mod_sixteen
#print axioms two_adic_additive
end PowerfulEuclid.CoefficientGrowth
