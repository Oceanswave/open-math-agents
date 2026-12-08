import QuarticCoverSieve
namespace PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9521
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem middle:validates .middle 9521 [4607, 4745, 4776, 4914]=true:=by decide +kernel
theorem plus:validates .plus 9521 [4111, 4449, 5072, 5410]=true:=by decide +kernel
theorem minus:validates .minus 9521 [136, 140, 9381, 9385]=true:=by decide +kernel
theorem excludes {r s z:ℕ} (rp:0<r) (sp:0<s) (zp:0<z) (rm:r<9521) (sm:s<9521):
    ¬(((r+s)%2=1 ∧ r^4+s^4=9521*z^2) ∨ (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=9521*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=9521*z^2+12*r^2*s^2)):=by
  have pr:Nat.Prime 9521:=by norm_num1
  rintro (⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩)
  · exact ruled_out pr middle sp zp rm sm (by change (r:ℤ)^4+s^4=9521*z^2;exact_mod_cast h : poly .middle (r:ℤ) s=(9521:ℤ)*z^2)
  · exact ruled_out pr plus sp zp rm sm (by change (r:ℤ)^4+4*s^4+12*r^2*s^2=9521*z^2;exact_mod_cast h : poly .plus (r:ℤ) s=(9521:ℤ)*z^2)
  · have hz:(r:ℤ)^4+4*s^4=9521*z^2+12*r^2*s^2:=by exact_mod_cast h
    exact ruled_out pr minus sp zp rm sm (by change (r:ℤ)^4+4*s^4-12*r^2*s^2=9521*z^2;linarith only [hz])
#print axioms excludes
end PowerfulEuclid.CongruentFilter.CoverSieve.CoverBox9521
