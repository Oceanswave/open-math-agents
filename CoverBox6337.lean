import QuarticCoverSieve
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6337
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem middle:validates .middle 6337 [338, 3131, 3206, 5999]=true:=by decide +kernel
theorem plus:validates .plus 6337 [2512, 3113, 3224, 3825]=true:=by decide +kernel
theorem minus:validates .minus 6337 [2791, 2795, 3542, 3546]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<6337) (sm:s<6337):
    ¬(((r+s)%2=1 ∧ r^4+s^4=6337*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=6337*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=6337*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 6337:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=6337*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(6337:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=6337*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(6337:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=6337*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=6337*z^2;linarith only [hz])
#print axioms excludes
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox6337
