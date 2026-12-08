import QuarticCoverSieve
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7121
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem middle:validates .middle 7121 [225, 2975, 4146, 6896]=true:=by decide +kernel
theorem plus:validates .plus 7121 [1194, 2815, 4306, 5927]=true:=by decide +kernel
theorem minus:validates .minus 7121 [3198, 3202, 3919, 3923]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<7121) (sm:s<7121):
    ¬(((r+s)%2=1 ∧ r^4+s^4=7121*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=7121*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=7121*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 7121:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=7121*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(7121:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=7121*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(7121:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=7121*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=7121*z^2;linarith only [hz])
#print axioms excludes
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox7121
