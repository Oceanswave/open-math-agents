import OMAStatements.S_mo_143830
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · let S : Subring (ℤ√2) :=
      { carrier := {z : ℤ√2 | 2 ∣ z.im}
        zero_mem' := dvd_zero 2
        add_mem' := fun ha hb => dvd_add ha hb
        one_mem' := dvd_zero 2
        mul_mem' := fun {a b} ha hb =>
          dvd_add (dvd_mul_of_dvd_right hb a.re) (dvd_mul_of_dvd_left ha b.re)
        neg_mem' := fun ha => dvd_neg.mpr ha }
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ S := by
      rw [Subring.closure_le]
      intro z hz
      change 2 ∣ z.im
      have hnorm : z.re * z.re - 2 * z.im * z.im = 1 := hz
      rcases Int.even_or_odd' z.im with ⟨kb, hb | hb⟩
      · exact ⟨kb, hb⟩
      · rcases Int.even_or_odd' z.re with ⟨ka, ha | ha⟩
        · have h1 : 2 * (2 * (ka * ka) - z.im * z.im) = 1 := by
            rw [← hnorm, ha]
            ring
          omega
        · have h1 : 4 * (ka * ka + ka - 2 * (kb * kb + kb)) - 1 = z.re * z.re - 2 * z.im * z.im := by
            rw [ha, hb]
            ring
          rw [hnorm] at h1
          omega
    intro htop
    have hmem : (⟨0, 1⟩ : ℤ√2) ∈ S := hle (htop.symm ▸ Subring.mem_top (⟨0, 1⟩ : ℤ√2))
    rcases hmem with ⟨k, hk⟩
    change (1 : ℤ) = 2 * k at hk
    omega
  · set T : Subring (ℤ√3) := Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1}
    have h21 : (⟨2, 1⟩ : ℤ√3) ∈ T :=
      Subring.subset_closure (show Zsqrtd.norm (⟨2, 1⟩ : ℤ√3) = 1 by norm_num [Zsqrtd.norm])
    have hsq : (⟨0, 1⟩ : ℤ√3) ∈ T := by
      have heq : (⟨2, 1⟩ : ℤ√3) - ((2 : ℤ) : ℤ√3) = ⟨0, 1⟩ := by
        ext <;> simp
      exact heq ▸ T.sub_mem h21 (intCast_mem T 2)
    rw [Subring.eq_top_iff']
    intro z
    have hz : ((z.re : ℤ) : ℤ√3) + ((z.im : ℤ) : ℤ√3) * ⟨0, 1⟩ = z := by
      ext <;> simp
    exact hz ▸ T.add_mem (intCast_mem T z.re) (T.mul_mem (intCast_mem T z.im) hsq)
