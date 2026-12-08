import EventualPeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open MinkowskiSeparation.Swaps MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

noncomputable def productMass (b d z:ℝ):ℝ :=
  ((2*b+d)+(b+d)*z)*((b+d)+(b+2*d)*z)

theorem mass_product (s:Box) (z:ℝ) : pairMass s z=productMass s.b s.d z := by
  unfold pairMass productMass leftMass rightMass mass;ring

theorem five_identity (b d z:ℝ) :
    ((2+z)*(1+z))*(productMass b d z-5*b*d*energy 1 z)=
      ((2+z)*(1+z)*b-((1+z)^2+2*z)*d)^2+(1-z)^2*energy 1 z*d^2 := by
  unfold productMass energy;ring

theorem five_bound {b d z:ℝ} (zp:0≤ z) : 5*b*d*energy 1 z≤ productMass b d z := by
  have e:0 < energy 1 z:=by unfold energy;positivity
  have positive:0 < (2+z)*(1+z):=by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ positive
  rw [five_identity];positivity

theorem five_equality {b d z:ℝ} (dp:0 < d) (zp:0≤ z) :
    productMass b d z=5*b*d*energy 1 z ↔ z=1 ∧ b=d := by
  constructor
  · intro eq
    have h:=five_identity b d z
    rw [eq,sub_self,mul_zero] at h
    have ep:0 < energy 1 z:=by unfold energy;positivity
    have e:z=1:=by
      by_contra ne
      have pos:0 < (1-z)^2*energy 1 z*d^2:=mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h=>ne h.symm))) ep) (sq_pos_of_pos dp)
      linarith only [h,sq_nonneg ((2+z)*(1+z)*b-((1+z)^2+2*z)*d),pos]
    subst z
    norm_num at h
    constructor
    · rfl
    · nlinarith only [h,sq_nonneg (b-d),sq_eq_zero_iff.mp (show (6*b-6*d)^2=0 by nlinarith only [h])]
  · rintro ⟨rfl,rfl⟩;unfold productMass energy;ring

theorem upper_bound {b d z:ℝ} (bp:0 < b) (dp:0 < d) (zp:0 < z) :
    productMass b d z < (b+d)*(b+d+max b d)*energy 1 z := by
  rcases le_total b d with bd|db
  · rw [max_eq_right bd]
    have nz:0 < z*d*(2*b+3*d):=by positivity
    have rest:0≤(d-b)*(d+b):=mul_nonneg (sub_nonneg.mpr bd) (by positivity)
    unfold productMass energy;nlinarith only [nz,rest]
  · rw [max_eq_left db]
    have nz:0 < z*b*(3*b+2*d):=by positivity
    have rest:0≤(b-d)*(b+d)*z^2:=mul_nonneg (mul_nonneg (sub_nonneg.mpr db) (by positivity)) (sq_nonneg z)
    unfold productMass energy;nlinarith only [nz,rest]

theorem area_filters {y:ℝ} (swaps:swapConditions y) :
    ∃ T:ℕ,∀ n≥T,let s:=cellAt y n
      (bit y n=false → bit y (n+1)=true → 5*s.b*s.d < 4*s.m) ∧
      (bit y n=true → bit y (n+1)=false → 4*s.m < (s.b+s.d)*(s.b+s.d+max s.b s.d)) := by
  obtain ⟨T,ok⟩:=swaps
  refine ⟨T,?_⟩
  intro n late
  let s:=cellAt y n
  let z:=tailAt y n
  obtain ⟨zp,left,right⟩:=ok n late
  change 0 < z at zp
  have bp:0 < (s.b:ℝ):=by exact_mod_cast positive n (address y n)
  have dp:0 < (s.d:ℝ):=by exact_mod_cast positive n (address y n+1)
  have ep:0 < energy 1 z:=by unfold energy;positivity
  constructor
  · intro first second
    have u:=left first second
    rw [mass_product] at u
    have v:=le_trans (five_bound (b:=(s.b:ℝ)) (d:=(s.d:ℝ)) zp.le) u
    have le:5*s.b*s.d≤4*s.m:=by exact_mod_cast ((mul_le_mul_iff_left₀ ep).mp v)
    apply lt_of_le_of_ne le
    intro eq
    have div:5∣4*(2^n:ℕ):=by change 5*s.b*s.d=4*(2^n:ℕ) at eq;exact ⟨s.b*s.d,by linarith only [eq]⟩
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp div with h|h
    · exact (by decide : ¬5∣(4:ℕ)) h
    · exact (by decide : ¬5∣(2:ℕ)) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)
  · intro first second
    have v:=right first second
    rw [mass_product] at v
    have w:=v.trans_lt (upper_bound bp dp zp)
    exact_mod_cast ((mul_lt_mul_iff_left₀ ep).mp w)

#print axioms five_bound
#print axioms five_equality
#print axioms upper_bound
#print axioms area_filters
end MinkowskiSeparation.MixedGrowth.Chords.Swap

