import NativeClassifierBounds
import ConicFrontier28673x353601281
namespace PowerfulEuclid
open OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H3_R1

theorem lower_classification_cofactor : H1 := by
  intro b k x y lo hi pr co eq lim
  exact (not_lt_of_ge (PowerfulCofactorCharts.lower28673 lo pr co eq lim).1) hi

theorem classification_shapes : H2 := by
  intro b k x y lo hi size sq pr md first kp xp xy yp co eq lim _
  obtain ⟨floor,_,_,p|s|t⟩:=conic_frontier lo hi sq pr md first kp xp xy yp co eq lim
  · exact ⟨floor,Or.inl ⟨p.1,p.2.1⟩⟩
  · obtain ⟨a,d,ap,dp,lt,prod,_,dl,du⟩:=s
    exact ⟨floor,Or.inr ⟨a,d,ap.1,ap.2,dp.1,dp.2,lt,prod,dl,du⟩⟩
  · obtain ⟨_,_,a,c,d,ap,cp,dp,ac,cd,prod,_⟩:=t
    have fac (v:ℕ) (h:v.Prime) (dv:v∣b) : v∈b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨h,dv,by omega⟩
    have ha:=fac a ap.1 (prod ▸ (dvd_mul_right a c).trans (dvd_mul_right (a*c) d))
    have hc:=fac c cp.1 (prod ▸ (dvd_mul_left c a).trans (dvd_mul_right (a*c) d))
    have hd:=fac d dp.1 (prod ▸ dvd_mul_left d (a*c))
    let T:Finset ℕ:={a,c,d}
    have sub:T⊆b.primeFactors:=by
      intro v hv
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    have count:=Finset.card_le_card sub
    have three:T.card=3:=by simp [T,ac.ne,cd.ne,(ac.trans cd).ne]
    omega
#print axioms lower_classification_cofactor
#print axioms classification_shapes
end PowerfulEuclid

