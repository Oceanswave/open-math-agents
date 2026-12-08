import NativeClassifierBounds
/-! Exact integer bounds for the squarefree part, cofactor and smaller prime factor. Credit: @Oceanswave. -/
theorem PowerfulEuclid.classifier_caps : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H3_R1.H3 := by
  intro b k hk lim
  have cap:b≤1554494099:=by
    by_contra! big
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left big 3) (Nat.pow_le_pow_left hk 2)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1554494100^3*28673^2).trans h)) lim
  refine ⟨cap,?_,?_⟩
  · intro large
    by_contra! big
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left large 3) (Nat.pow_le_pow_left big 2)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤353601281^3*264294^2).trans h)) lim
  · rintro a d lt rfl
    by_contra! large
    have h:=Nat.mul_le_mul (show 39428≤a by omega) (show 39428≤d by omega)
    omega
#print axioms PowerfulEuclid.classifier_caps
