import FinitePrimePairsReduction
import ConicFrontier28673x353601281
namespace PowerfulEuclid

theorem native_two_factor_classification : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1.H3 := by
  intro b k x y lower upper size sq allowed md start allowedK xp xy yp cop eq limit
  obtain ⟨floor,km,cap,prime|semi|triple⟩:=conic_frontier lower upper sq allowed md start allowedK xp xy yp cop eq limit
  · exact ⟨floor,cap,km,Or.inl prime⟩
  · obtain ⟨a,d,ap,dp,lt,prod,aa,dl,du⟩:=semi
    exact ⟨floor,cap,km,Or.inr ⟨a,d,ap.1,ap.2,dp.1,dp.2,lt,prod,aa,dl,du⟩⟩
  · obtain ⟨_,_,a,c,d,ap,cp,dp,ac,cd,prod,_⟩:=triple
    have inB (v:ℕ) (pr:v.Prime) (dv:v∣b) : v∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩
    have am:=inB a ap.1 (prod ▸ (dvd_mul_right a c).trans (dvd_mul_right (a*c) d))
    have cm:=inB c cp.1 (prod ▸ (dvd_mul_left c a).trans (dvd_mul_right (a*c) d))
    have dm:=inB d dp.1 (prod ▸ dvd_mul_left d (a*c))
    let triple : Finset ℕ:={a,c,d}
    have sub : triple⊆b.primeFactors:=by
      intro v hv
      simp only [triple,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    have count:=Finset.card_le_card sub
    have three : triple.card=3:=by simp [triple,ac.ne,cd.ne,(ac.trans cd).ne]
    omega
#print axioms native_two_factor_classification
end PowerfulEuclid
