import QuarticCoverSieve
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5233
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem middle:validates .middle 5233 [696, 1812, 3421, 4537]=true:=by decide +kernel
theorem plus:validates .plus 5233 [1781, 1998, 3235, 3452]=true:=by decide +kernel
theorem minus:validates .minus 5233 [1114, 1118, 4115, 4119]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<5233) (sm:s<5233):
    ¬(((r+s)%2=1 ∧ r^4+s^4=5233*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=5233*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=5233*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 5233:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=5233*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(5233:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=5233*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(5233:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=5233*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=5233*z^2;linarith only [hz])
#print axioms excludes
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox5233
