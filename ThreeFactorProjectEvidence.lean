import AtMostTwoFactors
import NativeMidprimeReduction
namespace PowerfulEuclid

theorem project_middle_primes : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro b k x y lower upper size sq allowed md start allowedK xp xy yp cop eq limit
  obtain ⟨a,c,d,ap,cp,dp,ac,cd,prod,_,pair,cl,cu,_,_⟩:=
    PrimeFactorBound.SmallComplement.middle_window_256_512 lower upper sq allowed md start allowedK xp xy yp cop eq limit size
  have amin : 17≤a:=by
    by_contra! small
    exact (by decide +kernel : ∀ i:Fin 17,i.val.Prime → i.val%8≠1) ⟨a,small⟩ ap.1 ap.2
  have cap:=(PowerfulCofactorCharts.lower28673 start allowedK cop eq limit).2
  have mult : b=a*(c*d):=by rw [prod,Nat.mul_assoc]
  have cut:=Nat.mul_le_mul_right (c*d) amin
  rw [←mult] at cut
  exact ⟨cap,c,d,cp.1,cp.2,dp.1,dp.2,cd,cl,cu,pair,cut.trans cap,mult ▸ dvd_mul_left (c*d) a⟩

theorem project_three_primes_closed : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro b k x y lo hi card sf p s w _ filter _ xp xy yh co eq cap
  have no:=at_most_two_factors lo hi sf p filter.1 s w xp xy yh co eq cap
  omega

theorem project_three_or_four_closed : OMA.R_mo_191889_R1_H3_R1_H2_R2.H2 := by
  intro b k x y lo hi card sf p s w _ filter _ xp xy yh co eq cap
  have no:=at_most_two_factors lo hi sf p filter.1 s w xp xy yh co eq cap
  omega
#print axioms project_middle_primes
#print axioms project_three_primes_closed
#print axioms project_three_or_four_closed
end PowerfulEuclid
