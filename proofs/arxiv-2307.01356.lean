import OMAStatements.S_arxiv_2307_01356
import Mathlib

/-!
# Proof of arXiv:2307.01356 (`lem:compare_mu_p_to_slice`): biased up-closure vs uniform measure

For `k = 0`, both sides vanish if `n > 0` (since `Fin n → Fin 0` is empty) and agree directly if
`n = 0`. For `k ≥ 1`, let `w k p S = p^|S| (1 - p)^(k - |S|)` be the one-block `p`-biased weight.
By `Fintype.prod_add`, `∑ S, w k p S = 1`. Swapping coordinates via `Equiv.swap` shows that
`∑ S, if a ∈ S then w k p S / |S| else 0` is independent of `a : Fin k`, and summing over all `a`
gives `(1 - (1 - p)^k) / k`. Taking the `n`-fold product via `Fintype.prod_sum` yields, for every
`z : Fin n → Fin k`,
`((1 - (1 - p)^k) / k)^n = ∑ x, if (∀ i, z i ∈ x i) then (∏ i, w k p (x i)) / (∏ i, |x i|) else 0`.
Summing over `z ∈ A`, swapping summation order, and bounding the number of `z ∈ A` with
`∀ i, z i ∈ x i` by `|Fintype.piFinset x| = ∏ i, |x i|` gives the inequality.
-/

-- Credit: @Oceanswave

open OMA.S_arxiv_2307_01356

private noncomputable def blockW (k : ℕ) (p : ℝ) (S : Finset (Fin k)) : ℝ :=
  p ^ S.card * (1 - p) ^ (k - S.card)

private lemma sum_blockW (k : ℕ) (p : ℝ) : ∑ S : Finset (Fin k), blockW k p S = 1 := by
  have h1 : (∏ _ : Fin k, (p + (1 - p))) = 1 := by simp
  rw [Fintype.prod_add] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [blockW, Finset.card_compl, Fintype.card_fin]

private lemma sum_blockW_div_card {k : ℕ} (hk : 0 < k) (p : ℝ) (a : Fin k) :
    (∑ S : Finset (Fin k), if a ∈ S then blockW k p S / (S.card : ℝ) else 0) =
      (1 - (1 - p) ^ k) / (k : ℝ) := by
  let f : Fin k → ℝ := fun b =>
    ∑ S : Finset (Fin k), if b ∈ S then blockW k p S / (S.card : ℝ) else 0
  have hsym : ∀ b : Fin k, f b = f a := by
    intro b
    refine Fintype.sum_equiv (Equiv.finsetCongr (Equiv.swap b a)) _ _ fun S => ?_
    have hmem : a ∈ (Equiv.finsetCongr (Equiv.swap b a)) S ↔ b ∈ S := by
      change a ∈ S.map (Equiv.swap b a).toEmbedding ↔ b ∈ S
      rw [Finset.mem_map]
      constructor
      · rintro ⟨x, hx, hxa⟩
        have hxb : x = b :=
          (Equiv.swap b a).injective (hxa.trans (Equiv.swap_apply_left b a).symm)
        rwa [← hxb]
      · intro hb
        exact ⟨b, hb, Equiv.swap_apply_left b a⟩
    have hcard : ((Equiv.finsetCongr (Equiv.swap b a)) S).card = S.card := Finset.card_map _
    simp only [blockW, hmem, hcard]
  have htot : ∑ b : Fin k, f b = 1 - (1 - p) ^ k := by
    dsimp only [f]
    rw [Finset.sum_comm]
    have hinner : ∀ S : Finset (Fin k),
        (∑ b : Fin k, if b ∈ S then blockW k p S / (S.card : ℝ) else 0) =
          if S = ∅ then 0 else blockW k p S := by
      intro S
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      by_cases hS : S = ∅
      · simp [hS]
      · have hne : (S.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
        rw [if_neg hS, mul_div_cancel₀ _ hne]
    simp_rw [hinner]
    have hadd :
        (∑ S : Finset (Fin k), if S = ∅ then 0 else blockW k p S) + blockW k p ∅ = 1 := by
      have h0 : blockW k p ∅ = ∑ S : Finset (Fin k), if S = ∅ then blockW k p S else 0 := by
        simp
      rw [h0, ← Finset.sum_add_distrib]
      have hpoint :
          (∑ S : Finset (Fin k),
              ((if S = ∅ then 0 else blockW k p S) + if S = ∅ then blockW k p S else 0)) =
            ∑ S : Finset (Fin k), blockW k p S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> simp
      rw [hpoint, sum_blockW]
    have hempty : blockW k p ∅ = (1 - p) ^ k := by simp [blockW]
    linarith
  have hconst : ∑ b : Fin k, f b = (k : ℝ) * f a := by
    calc ∑ b : Fin k, f b = ∑ _ : Fin k, f a := Finset.sum_congr rfl fun b _ => hsym b
      _ = (k : ℝ) * f a := by simp
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  change f a = (1 - (1 - p) ^ k) / (k : ℝ)
  rw [eq_div_iff hk_ne, mul_comm]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := by
  intro k n p hp hp1 A
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, sub_self, div_one]
      by_cases hA : A = ∅
      · simp [hA, embed, upClosure, muP]
      · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hA
        have hAeq : A = {z} := by
          ext z'
          simp only [Finset.mem_singleton]
          exact ⟨fun _ => funext fun i => i.elim0, fun h => h ▸ hz⟩
        have hBeq : upClosure (embed A) = {fun i => {z i}} := by
          ext x
          simp only [upClosure, embed, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_singleton]
          constructor
          · intro _
            exact funext fun i => i.elim0
          · rintro rfl
            exact ⟨fun i => {z i}, ⟨z, hz, rfl⟩, fun i => i.elim0⟩
        rw [hBeq, hAeq]
        simp [muP]
    | succ m =>
      have hA : A = ∅ := by
        ext z
        exact False.elim ((z ⟨0, Nat.succ_pos m⟩).elim0)
      simp [hA, embed, upClosure, muP]
  · have hp0 : 0 ≤ 1 - p := by linarith
    have hw_nonneg : ∀ S : Finset (Fin k), 0 ≤ blockW k p S :=
      fun S => mul_nonneg (pow_nonneg (le_of_lt hp) _) (pow_nonneg hp0 _)
    have h1mp_lt : (1 - p) ^ k < 1 := pow_lt_one₀ hp0 (by linarith) (Nat.ne_of_gt hk)
    have hden_pos : 0 < (1 - (1 - p) ^ k) ^ n := pow_pos (by linarith) n
    have hmu_eq : muP n k p (upClosure (embed A)) =
        ∑ x ∈ upClosure (embed A), ∏ i : Fin n, blockW k p (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [blockW]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hle : ∀ i : Fin n, (x i).card ≤ k := fun i =>
        (Finset.card_le_univ (x i)).trans_eq (Fintype.card_fin k)
      have hadd : (∑ i : Fin n, (k - (x i).card)) + (∑ i : Fin n, (x i).card) = n * k := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin n, (k - (x i).card + (x i).card)
            = ∑ _ : Fin n, k := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
          _ = n * k := by simp
      exact (Nat.eq_sub_of_add_eq hadd).symm
    have hpoint_z : ∀ z : Fin n → Fin k,
        ((1 - (1 - p) ^ k) / (k : ℝ)) ^ n =
          ∑ x : Fin n → Finset (Fin k),
            if ∀ i, z i ∈ x i then (∏ i, blockW k p (x i)) / (∏ i, ((x i).card : ℝ)) else 0 := by
      intro z
      calc ((1 - (1 - p) ^ k) / (k : ℝ)) ^ n
          = ∏ i : Fin n, ((1 - (1 - p) ^ k) / (k : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ i : Fin n,
              ∑ S : Finset (Fin k), if z i ∈ S then blockW k p S / (S.card : ℝ) else 0 := by
            refine Finset.prod_congr rfl fun i _ => (sum_blockW_div_card hk p (z i)).symm
        _ = ∑ x : Fin n → Finset (Fin k),
              ∏ i : Fin n, if z i ∈ x i then blockW k p (x i) / ((x i).card : ℝ) else 0 :=
            Fintype.prod_sum _
        _ = ∑ x : Fin n → Finset (Fin k),
              if ∀ i, z i ∈ x i then
                (∏ i, blockW k p (x i)) / (∏ i, ((x i).card : ℝ))
              else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hzx : ∀ i, z i ∈ x i
            · rw [if_pos hzx, ← Finset.prod_div_distrib]
              exact Finset.prod_congr rfl fun i _ => if_pos (hzx i)
            · rw [if_neg hzx]
              push Not at hzx
              obtain ⟨i, hi⟩ := hzx
              exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    have hmemB : ∀ x : Fin n → Finset (Fin k),
        x ∈ upClosure (embed A) ↔ ∃ z ∈ A, ∀ i, z i ∈ x i := by
      intro x
      simp only [upClosure, embed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hyx⟩
        exact ⟨z, hz, fun i => Finset.singleton_subset_iff.mp (hyx i)⟩
      · rintro ⟨z, hz, hzx⟩
        exact ⟨fun i => {z i}, ⟨z, hz, rfl⟩, fun i => Finset.singleton_subset_iff.mpr (hzx i)⟩
    have hmain_le : (A.card : ℝ) * ((1 - (1 - p) ^ k) / (k : ℝ)) ^ n ≤
        muP n k p (upClosure (embed A)) := by
      calc (A.card : ℝ) * ((1 - (1 - p) ^ k) / (k : ℝ)) ^ n
          = ∑ z ∈ A, ((1 - (1 - p) ^ k) / (k : ℝ)) ^ n := by simp
        _ = ∑ z ∈ A, ∑ x : Fin n → Finset (Fin k),
              if ∀ i, z i ∈ x i then
                (∏ i, blockW k p (x i)) / (∏ i, ((x i).card : ℝ))
              else 0 := Finset.sum_congr rfl fun z _ => hpoint_z z
        _ = ∑ x : Fin n → Finset (Fin k), ∑ z ∈ A,
              if ∀ i, z i ∈ x i then
                (∏ i, blockW k p (x i)) / (∏ i, ((x i).card : ℝ))
              else 0 := Finset.sum_comm
        _ = ∑ x ∈ upClosure (embed A), ∑ z ∈ A,
              if ∀ i, z i ∈ x i then
                (∏ i, blockW k p (x i)) / (∏ i, ((x i).card : ℝ))
              else 0 := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
            apply Finset.sum_eq_zero
            intro z hz
            have hnot : ¬ ∀ i, z i ∈ x i := fun h => hx ((hmemB x).mpr ⟨z, hz, h⟩)
            exact if_neg hnot
        _ ≤ ∑ x ∈ upClosure (embed A), ∏ i : Fin n, blockW k p (x i) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            obtain ⟨z₀, _, hz₀⟩ := (hmemB x).mp hx
            have hprod_pos : (0 : ℝ) < ∏ i : Fin n, ((x i).card : ℝ) :=
              Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z₀ i, hz₀ i⟩)
            have hsub : A.filter (fun z => ∀ i, z i ∈ x i) ⊆ Fintype.piFinset x :=
              fun z hz => Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hz).2
            have hcard_le : ((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) ≤
                ∏ i : Fin n, ((x i).card : ℝ) := by
              have hnat : (A.filter (fun z => ∀ i, z i ∈ x i)).card ≤ ∏ i : Fin n, (x i).card :=
                (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset x)
              exact_mod_cast hnat
            have hwnn : 0 ≤ ∏ i : Fin n, blockW k p (x i) :=
              Finset.prod_nonneg fun i _ => hw_nonneg (x i)
            rw [← mul_div_assoc, div_le_iff₀ hprod_pos]
            calc ((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) * ∏ i : Fin n, blockW k p (x i)
                ≤ (∏ i : Fin n, ((x i).card : ℝ)) * ∏ i : Fin n, blockW k p (x i) :=
                  mul_le_mul_of_nonneg_right hcard_le hwnn
              _ = (∏ i : Fin n, blockW k p (x i)) * ∏ i : Fin n, ((x i).card : ℝ) := mul_comm _ _
        _ = muP n k p (upClosure (embed A)) := hmu_eq.symm
    rw [le_div_iff₀ hden_pos]
    rw [div_pow] at hmain_le
    calc (A.card : ℝ) / (k : ℝ) ^ n * (1 - (1 - p) ^ k) ^ n
        = (A.card : ℝ) * ((1 - (1 - p) ^ k) ^ n / (k : ℝ) ^ n) := by ring
      _ ≤ muP n k p (upClosure (embed A)) := hmain_le
