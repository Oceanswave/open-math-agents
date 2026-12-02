import OMAStatements.S_mo_214771
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  dsimp only
  set pairs := (Finset.Icc 1 n).product (Finset.Icc 1 n)
  set lcms := pairs.image (fun ab => Nat.lcm ab.1 ab.2)
  set products := pairs.image (fun ab => ab.1 * ab.2)
  have hsub : lcms ⊆ products := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, han⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbn⟩
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hg_dvd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hq1 : 1 ≤ b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb1 hg_dvd) hg_pos
    have hqn : b / Nat.gcd a b ≤ n := (Nat.div_le_self b (Nat.gcd a b)).trans hbn
    refine Finset.mem_image.mpr ⟨(a, b / Nat.gcd a b), ?_, ?_⟩
    · exact Finset.mk_mem_product (Finset.mem_Icc.mpr ⟨ha1, han⟩) (Finset.mem_Icc.mpr ⟨hq1, hqn⟩)
    · have hmul : Nat.gcd a b * Nat.lcm a b = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by
        rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' hg_dvd]
      exact (Nat.mul_left_cancel hg_pos hmul).symm
  refine ⟨Finset.card_le_card hsub,
    fun hn => Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)⟩
  refine ⟨n * n, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(n, n),
      Finset.mk_mem_product (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), rfl⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, han⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbn⟩
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hprod : Nat.gcd a b * (n * n) = a * b := by
      rw [← heq, Nat.gcd_mul_lcm]
    have hnn_le : n * n ≤ a * b := by
      rw [← hprod]
      exact Nat.le_mul_of_pos_left (n * n) hg_pos
    have ha_eq : a = n := by
      by_contra hne
      have hlt : a < n := lt_of_le_of_ne han hne
      have : a * b < n * n :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hb1) (Nat.mul_le_mul_left n hbn)
      omega
    have hb_eq : b = n := by
      by_contra hne
      have hlt : b < n := lt_of_le_of_ne hbn hne
      have : a * b < n * n :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt ha1) (Nat.mul_le_mul_right n han)
      omega
    rw [ha_eq, hb_eq] at hprod
    have hgn : n ≤ Nat.gcd n n :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (by omega)) (Nat.dvd_gcd dvd_rfl dvd_rfl)
    have h2 : 2 * (n * n) ≤ n * n := by
      calc 2 * (n * n) ≤ Nat.gcd n n * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
        _ = n * n := hprod
    have hnn_pos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    omega
