import OMAStatements.S_mo_86468
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-86468`

Disproves Valerio Capraro's variational principle conjecture for countable amenable groups
using the Baumslag-Solitar group `BS(1, 2) = ℤ[1/2] ⋊ ℤ`, modelled explicitly as pairs
`(x, n) ∈ ℚ × ℤ` with `x = a * 2^(-m)` and product `(x, n) * (y, m) = (x + 2^n * y, n + m)`.

Take `f = 1_A` where `A = {(x, n) | ∃ k : ℤ, x = k * 2^n}`.
1. Pointwise on `BS(1, 2)`, `f g = f (g * (0, 1)) + f (g * (-1, 1))` (splitting `k` by parity),
   so every right-invariant mean `ρ` satisfies `ρ f = ρ f + ρ f`, hence `ρ f = 0`, and therefore
   `Phi f lam ρ = lam 0 = 0`.
2. Using an ultrafilter limit `lam` of uniform averages over the Følner boxes
   `F_N = {(u * 2^n, n) | n ∈ [-2(N+1), -(N+1)), u ∈ [0, 2^(3(N+1)))} ⊆ A`,
   `lam` is a left-invariant mean with `lam f = 1`.
3. Evaluating at the point-mass mean `μ h = h 1` gives `Phi f lam μ = lam f = 1 > 0 = Phi f lam ρ`.
-/

open Filter Topology
open OMA.S_mo_86468 (Bdd IsMean IsLeftInv IsRightInv Phi)

namespace OMA.S_mo_86468.DisproofAux

private structure BS where
  x : ℚ
  n : ℤ
  hx : ∃ m : ℕ, ∃ a : ℤ, x = (a : ℚ) * (2 : ℚ) ^ (-(m : ℤ))

private lemma BS.ext {g h : BS} (hx : g.x = h.x) (hn : g.n = h.n) : g = h := by
  cases g; cases h; simp only [BS.mk.injEq]; exact ⟨hx, hn⟩

private lemma dyadic_mul (g h : BS) :
    ∃ M : ℕ, ∃ c : ℤ, g.x + (2 : ℚ) ^ g.n * h.x = (c : ℚ) * (2 : ℚ) ^ (-(M : ℤ)) := by
  rcases g.hx with ⟨m, a, ha⟩
  rcases h.hx with ⟨r, b, hb⟩
  let M : ℕ := m + r + g.n.natAbs
  let e1 : ℕ := M - m
  let e2 : ℕ := (g.n - (r : ℤ) + (M : ℤ)).toNat
  have he1 : (e1 : ℤ) + (-(M : ℤ)) = -(m : ℤ) := by
    have hm : m ≤ M := by omega
    omega
  have he2_nonneg : 0 ≤ g.n - (r : ℤ) + (M : ℤ) := by
    have hna : -(g.n.natAbs : ℤ) ≤ g.n := by omega
    omega
  have he2 : (e2 : ℤ) + (-(M : ℤ)) = g.n + (-(r : ℤ)) := by
    have hto : (e2 : ℤ) = g.n - (r : ℤ) + (M : ℤ) := Int.toNat_of_nonneg he2_nonneg
    omega
  refine ⟨M, a * (2 : ℤ) ^ e1 + b * (2 : ℤ) ^ e2, ?_⟩
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [ha, hb]
  push_cast
  rw [add_mul, mul_assoc, mul_assoc, ← zpow_natCast (2 : ℚ) e1, ← zpow_natCast (2 : ℚ) e2,
    ← zpow_add₀ h2, ← zpow_add₀ h2, he1, he2, zpow_add₀ h2]
  ring

private lemma dyadic_inv (g : BS) :
    ∃ M : ℕ, ∃ c : ℤ, -((2 : ℚ) ^ (-g.n) * g.x) = (c : ℚ) * (2 : ℚ) ^ (-(M : ℤ)) := by
  rcases g.hx with ⟨m, a, ha⟩
  let M : ℕ := m + g.n.natAbs
  let e : ℕ := (-g.n - (m : ℤ) + (M : ℤ)).toNat
  have he_nonneg : 0 ≤ -g.n - (m : ℤ) + (M : ℤ) := by
    have hna : g.n ≤ (g.n.natAbs : ℤ) := by omega
    omega
  have he : (e : ℤ) + (-(M : ℤ)) = -g.n + (-(m : ℤ)) := by
    have hto : (e : ℤ) = -g.n - (m : ℤ) + (M : ℤ) := Int.toNat_of_nonneg he_nonneg
    omega
  refine ⟨M, -a * (2 : ℤ) ^ e, ?_⟩
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [ha]
  push_cast
  rw [mul_assoc, ← zpow_natCast (2 : ℚ) e, ← zpow_add₀ h2, he, zpow_add₀ h2]
  ring

private instance : Group BS where
  mul g h := ⟨g.x + (2 : ℚ) ^ g.n * h.x, g.n + h.n, dyadic_mul g h⟩
  one := ⟨0, 0, ⟨0, 0, by simp⟩⟩
  inv g := ⟨-((2 : ℚ) ^ (-g.n) * g.x), -g.n, dyadic_inv g⟩
  mul_assoc a b c := by
    apply BS.ext
    · change (a.x + (2 : ℚ) ^ a.n * b.x) + (2 : ℚ) ^ (a.n + b.n) * c.x =
        a.x + (2 : ℚ) ^ a.n * (b.x + (2 : ℚ) ^ b.n * c.x)
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    · exact add_assoc a.n b.n c.n
  one_mul a := by
    apply BS.ext
    · change 0 + (2 : ℚ) ^ (0 : ℤ) * a.x = a.x
      simp
    · exact zero_add a.n
  mul_one a := by
    apply BS.ext
    · change a.x + (2 : ℚ) ^ a.n * 0 = a.x
      simp
    · exact add_zero a.n
  inv_mul_cancel a := by
    apply BS.ext
    · change -((2 : ℚ) ^ (-a.n) * a.x) + (2 : ℚ) ^ (-a.n) * a.x = 0
      ring
    · exact neg_add_cancel a.n

private instance : Countable BS :=
  Function.Injective.countable (f := fun g : BS => (g.x, g.n)) fun _ _ h =>
    BS.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private def mkA (u n : ℤ) : BS :=
  ⟨(u : ℚ) * (2 : ℚ) ^ n, n, by
    let M : ℕ := (-n).toNat
    let e : ℕ := (n + (M : ℤ)).toNat
    have hM : 0 ≤ n + (M : ℤ) := by
      by_cases hn : 0 ≤ n
      · omega
      · have hto : (M : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        omega
    have he : (e : ℤ) + (-(M : ℤ)) = n := by
      have hto : (e : ℤ) = n + (M : ℤ) := Int.toNat_of_nonneg hM
      omega
    refine ⟨M, u * (2 : ℤ) ^ e, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℚ) e, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), he]⟩

private lemma mkA_injective : Function.Injective (fun p : ℤ × ℤ => mkA p.2 p.1) := by
  rintro ⟨n1, u1⟩ ⟨n2, u2⟩ h
  have hn : n1 = n2 := congrArg BS.n h
  subst hn
  have hx : (u1 : ℚ) * (2 : ℚ) ^ n1 = (u2 : ℚ) * (2 : ℚ) ^ n1 := congrArg BS.x h
  have h2 : (2 : ℚ) ^ n1 ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hu : (u1 : ℚ) = (u2 : ℚ) := mul_right_cancel₀ h2 hx
  exact Prod.ext rfl (Int.cast_injective hu)

private noncomputable def folnerBox (N : ℕ) : Finset BS := by
  classical
  let M : ℕ := N + 1
  exact (Finset.Ico (-(2 * (M : ℤ))) (-(M : ℤ)) ×ˢ
    Finset.Ico (0 : ℤ) ((2 : ℤ) ^ (3 * M))).image (fun p => mkA p.2 p.1)

private lemma card_folnerBox (N : ℕ) :
    (folnerBox N).card = (N + 1) * 2 ^ (3 * (N + 1)) := by
  classical
  let M : ℕ := N + 1
  have h1 : (Finset.Ico (-(2 * (M : ℤ))) (-(M : ℤ))).card = M := by
    rw [Int.card_Ico]
    omega
  have h2 : (Finset.Ico (0 : ℤ) ((2 : ℤ) ^ (3 * M))).card = 2 ^ (3 * M) := by
    rw [Int.card_Ico, sub_zero]
    have hpow : ((2 : ℤ) ^ (3 * M)) = ((2 ^ (3 * M) : ℕ) : ℤ) := by norm_cast
    rw [hpow]
    exact Int.toNat_natCast _
  dsimp only [folnerBox]
  rw [Finset.card_image_of_injective _ mkA_injective, Finset.card_product, h1, h2]

private lemma card_folnerBox_pos (N : ℕ) : 0 < (folnerBox N).card := by
  rw [card_folnerBox]
  positivity

private noncomputable def avg (N : ℕ) (h : BS → ℝ) : ℝ :=
  (∑ x ∈ folnerBox N, h x) / ((folnerBox N).card : ℝ)

private noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop

private noncomputable def lam (h : BS → ℝ) : ℝ :=
  limUnder (↑U : Filter ℕ) (fun N => avg N h)

private lemma abs_avg_le {h : BS → ℝ} {C : ℝ} (hC : ∀ x, |h x| ≤ C) (N : ℕ) :
    |avg N h| ≤ C := by
  have hpos : (0 : ℝ) < ((folnerBox N).card : ℝ) := Nat.cast_pos.mpr (card_folnerBox_pos N)
  rw [avg, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |∑ x ∈ folnerBox N, h x| ≤ ∑ x ∈ folnerBox N, |h x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ folnerBox N, C := Finset.sum_le_sum fun x _ => hC x
    _ = C * ((folnerBox N).card : ℝ) := by simp [mul_comm]

private lemma tendsto_lam {h : BS → ℝ} (hb : Bdd h) :
    Tendsto (fun N => avg N h) (↑U : Filter ℕ) (𝓝 (lam h)) := by
  rcases hb with ⟨C, hC⟩
  have hmem : ∀ N, avg N h ∈ Set.Icc (-C) C := fun N => abs_le.mp (abs_avg_le hC N)
  have hle : ↑(U.map (fun N => avg N h)) ≤ Filter.principal (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    have huniv : (fun N => avg N h) ⁻¹' Set.Icc (-C) C = Set.univ := by
      ext N; simp [hmem N]
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨L, _, hL⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (U.map (fun N => avg N h)) hle
  exact tendsto_nhds_limUnder ⟨L, hL⟩

private lemma lam_isMean : IsMean lam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    have hadd : (fun N => avg N (g + h)) = fun N => avg N g + avg N h := by
      funext N
      simp only [avg, Pi.add_apply, Finset.sum_add_distrib, add_div]
    have h1 : Tendsto (fun N => avg N (g + h)) (↑U : Filter ℕ) (𝓝 (lam (g + h))) := by
      rcases hg with ⟨C1, hC1⟩
      rcases hh with ⟨C2, hC2⟩
      refine tendsto_lam ⟨C1 + C2, fun x => ?_⟩
      exact (abs_add_le (g x) (h x)).trans (add_le_add (hC1 x) (hC2 x))
    have h2 : Tendsto (fun N => avg N (g + h)) (↑U : Filter ℕ) (𝓝 (lam g + lam h)) := by
      rw [hadd]
      exact (tendsto_lam hg).add (tendsto_lam hh)
    exact tendsto_nhds_unique h1 h2
  · intro c g hg
    have hsmul : (fun N => avg N (c • g)) = fun N => c * avg N g := by
      funext N
      simp only [avg, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
    have h1 : Tendsto (fun N => avg N (c • g)) (↑U : Filter ℕ) (𝓝 (lam (c • g))) := by
      rcases hg with ⟨C, hC⟩
      refine tendsto_lam ⟨|c| * C, fun x => ?_⟩
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
    have h2 : Tendsto (fun N => avg N (c • g)) (↑U : Filter ℕ) (𝓝 (c * lam g)) := by
      rw [hsmul]
      exact (tendsto_lam hg).const_mul c
    exact tendsto_nhds_unique h1 h2
  · intro g hg hnonneg
    refine ge_of_tendsto' (tendsto_lam hg) fun N => ?_
    exact div_nonneg (Finset.sum_nonneg fun x _ => hnonneg x) (Nat.cast_nonneg _)
  · have h1 : (fun N => avg N (1 : BS → ℝ)) = fun _ => (1 : ℝ) := by
      funext N
      have hne : ((folnerBox N).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (card_folnerBox_pos N))
      simp [avg, div_self hne]
    exact tendsto_nhds_unique (tendsto_lam ⟨1, fun _ => by simp⟩)
      (by simpa only [h1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) (↑U) (𝓝 1)))

private lemma lam_isLeftInv : IsLeftInv lam := by
  classical
  intro g h hb
  rcases hb with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (abs_nonneg (h 1)).trans (hC 1)
  rcases g.hx with ⟨m, a, ha⟩
  let k : ℤ := g.n
  let K : ℕ := k.natAbs
  let A : ℕ := a.natAbs
  have hdiff_tend : Tendsto (fun N => avg N (fun x => h (g * x)) - avg N h) atTop (𝓝 0) := by
    let N0 : ℕ := m + 2 * K + 2 * A * 2 ^ K + 2
    have hbound : ∀ᶠ N in atTop,
        ‖avg N (fun x => h (g * x)) - avg N h‖ ≤
          2 * C * ((2 * (K : ℝ)) * (1 / ((N : ℝ) + 1)) +
            (2 * (A : ℝ) * (2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (N + 1))) := by
      rw [Filter.eventually_atTop]
      refine ⟨N0, fun N hN => ?_⟩
      let M : ℕ := N + 1
      have hM_ge : m + 2 * K + 2 * A * 2 ^ K + 2 < M := by omega
      have h2K_le : 2 * K ≤ M := by omega
      have h2A_le : 2 * A * 2 ^ K ≤ 2 ^ M := by
        have hlt : ∀ n : ℕ, n < 2 ^ n := by
          intro n
          induction n with
          | zero => norm_num
          | succ n ih => rw [pow_succ]; omega
        have := hlt M
        omega
      let S : ℕ := A * 2 ^ (2 * M + K)
      have h2S_le : 2 * S ≤ 2 ^ (3 * M) := by
        calc
          2 * S = (2 * A * 2 ^ K) * 2 ^ (2 * M) := by
            dsimp only [S]
            rw [pow_add]
            ring
          _ ≤ 2 ^ M * 2 ^ (2 * M) := Nat.mul_le_mul_right _ h2A_le
          _ = 2 ^ (3 * M) := by rw [← pow_add]; congr 1; omega
      let Gns : Finset ℤ := Finset.Ico (-(2 * (M : ℤ)) + (K : ℤ)) (-(M : ℤ) - (K : ℤ))
      let Gus : Finset ℤ := Finset.Ico (S : ℤ) ((2 : ℤ) ^ (3 * M) - (S : ℤ))
      let Gbox : Finset BS := (Gns ×ˢ Gus).image (fun p => mkA p.2 p.1)
      have hGbox_sub : Gbox ⊆ (folnerBox N).filter (fun x => g * x ∈ folnerBox N) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨⟨n, u⟩, hnu, rfl⟩
        rw [Finset.mem_product] at hnu
        rcases hnu with ⟨hn, hu⟩
        rw [Finset.mem_Ico] at hn hu
        have hu2 : u < (2 : ℤ) ^ (3 * (N + 1)) - (S : ℤ) := hu.2
        rw [Finset.mem_filter]
        constructor
        · rw [folnerBox, Finset.mem_image]
          refine ⟨(n, u), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, rfl⟩
        · let e : ℕ := (-(m : ℤ) - k - n).toNat
          have hk_abs1 : -(K : ℤ) ≤ k := by omega
          have hk_abs2 : k ≤ (K : ℤ) := by omega
          have he_nonneg : 0 ≤ -(m : ℤ) - k - n := by omega
          have he_eq : (e : ℤ) = -(m : ℤ) - k - n := Int.toNat_of_nonneg he_nonneg
          have he_le : e ≤ 2 * M + K := by omega
          have hshift_le : (a * (2 : ℤ) ^ e).natAbs ≤ S := by
            rw [Int.natAbs_mul, Int.natAbs_pow]
            simpa only [S, A, show (2 : ℤ).natAbs = 2 by rfl] using
              Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) he_le)
          have hshift_bounds : -(S : ℤ) ≤ a * (2 : ℤ) ^ e ∧ a * (2 : ℤ) ^ e ≤ (S : ℤ) := by
            have hna : ∀ z : ℤ, -(z.natAbs : ℤ) ≤ z ∧ z ≤ (z.natAbs : ℤ) := fun z => by
              cases z with
              | ofNat n => simp
              | negSucc n => simp; omega
            have := hna (a * (2 : ℤ) ^ e)
            omega
          have hshift1 : -(S : ℤ) ≤ a * (2 : ℤ) ^ e := hshift_bounds.1
          have hshift2 : a * (2 : ℤ) ^ e ≤ (S : ℤ) := hshift_bounds.2
          have hmul_eq : g * mkA u n = mkA (u + a * (2 : ℤ) ^ e) (k + n) := by
            apply BS.ext
            · change g.x + (2 : ℚ) ^ g.n * ((u : ℚ) * (2 : ℚ) ^ n) =
                ((u + a * (2 : ℤ) ^ e : ℤ) : ℚ) * (2 : ℚ) ^ (k + n)
              have h2 : (2 : ℚ) ≠ 0 := by norm_num
              rw [ha]
              push_cast
              rw [add_mul, mul_assoc, ← zpow_natCast (2 : ℚ) e, ← zpow_add₀ h2,
                show (e : ℤ) + (k + n) = -(m : ℤ) by omega, zpow_add₀ h2]
              change (a : ℚ) * (2 : ℚ) ^ (-(m : ℤ)) + (2 : ℚ) ^ k * ((u : ℚ) * (2 : ℚ) ^ n) =
                (u : ℚ) * ((2 : ℚ) ^ k * (2 : ℚ) ^ n) + (a : ℚ) * (2 : ℚ) ^ (-(m : ℤ))
              ring
            · rfl
          rw [hmul_eq, folnerBox, Finset.mem_image]
          refine ⟨(k + n, u + a * (2 : ℤ) ^ e),
            Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, rfl⟩
      have hGbox_card : Gbox.card = (M - 2 * K) * (2 ^ (3 * M) - 2 * S) := by
        have h1 : Gns.card = M - 2 * K := by
          dsimp only [Gns]
          rw [Int.card_Ico]
          omega
        have h2 : Gus.card = 2 ^ (3 * M) - 2 * S := by
          dsimp only [Gus]
          rw [Int.card_Ico]
          have hpow_eq : ((2 : ℤ) ^ (3 * M)) = ((2 ^ (3 * M) : ℕ) : ℤ) := by norm_cast
          rw [hpow_eq]
          omega
        dsimp only [Gbox]
        rw [Finset.card_image_of_injective _ mkA_injective, Finset.card_product, h1, h2]
      let p1 : BS → Prop := fun x => g * x ∈ folnerBox N
      let p2 : BS → Prop := fun y => g⁻¹ * y ∈ folnerBox N
      have hbij_sum : ∑ x ∈ (folnerBox N).filter p1, h (g * x) =
          ∑ y ∈ (folnerBox N).filter p2, h y := by
        refine Finset.sum_nbij (g * ·) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.2, by simpa [p2] using hx.1⟩
        · intro x1 _ x2 _ heq
          exact mul_left_cancel heq
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_filter] at hy
          exact ⟨g⁻¹ * y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy.2, by simpa [p1] using hy.1⟩),
            by simp⟩
      have hbij_card : ((folnerBox N).filter p1).card = ((folnerBox N).filter p2).card := by
        have := Finset.sum_nbij (s := (folnerBox N).filter p1) (t := (folnerBox N).filter p2)
          (f := fun _ => (1 : ℕ)) (g := fun _ => (1 : ℕ)) (g * ·)
          (fun x hx => by
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.2, by simpa [p2] using hx.1⟩)
          (fun x1 _ x2 _ heq => mul_left_cancel heq)
          (fun y hy => by
            rw [Finset.mem_coe, Finset.mem_filter] at hy
            exact ⟨g⁻¹ * y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy.2, by simpa [p1] using hy.1⟩),
              by simp⟩)
          (fun _ _ => rfl)
        simpa using this
      have hsum_diff :
          (∑ x ∈ folnerBox N, h (g * x)) - (∑ y ∈ folnerBox N, h y) =
            (∑ x ∈ (folnerBox N).filter (fun x => ¬ p1 x), h (g * x)) -
              (∑ y ∈ (folnerBox N).filter (fun y => ¬ p2 y), h y) := by
        have hs1 := (Finset.sum_filter_add_sum_filter_not (folnerBox N) p1 (fun x => h (g * x))).symm
        have hs2 := (Finset.sum_filter_add_sum_filter_not (folnerBox N) p2 h).symm
        rw [hs1, hs2, hbij_sum]
        ring
      have hcard_not1 : ((folnerBox N).filter (fun x => ¬ p1 x)).card + ((folnerBox N).filter p1).card =
          (folnerBox N).card := by
        linarith [Finset.card_filter_add_card_filter_not (s := folnerBox N) p1]
      have hcard_not2 : ((folnerBox N).filter (fun y => ¬ p2 y)).card + ((folnerBox N).filter p2).card =
          (folnerBox N).card := by
        linarith [Finset.card_filter_add_card_filter_not (s := folnerBox N) p2]
      have hcard_le : Gbox.card ≤ ((folnerBox N).filter p1).card := Finset.card_le_card hGbox_sub
      have hnot_le1 : (((folnerBox N).filter (fun x => ¬ p1 x)).card : ℝ) ≤
          ((folnerBox N).card : ℝ) - (Gbox.card : ℝ) := by
        have : ((folnerBox N).filter (fun x => ¬ p1 x)).card + Gbox.card ≤ (folnerBox N).card := by omega
        have hcast : (((folnerBox N).filter (fun x => ¬ p1 x)).card : ℝ) + (Gbox.card : ℝ) ≤
            ((folnerBox N).card : ℝ) := by exact_mod_cast this
        linarith
      have hnot_le2 : (((folnerBox N).filter (fun y => ¬ p2 y)).card : ℝ) ≤
          ((folnerBox N).card : ℝ) - (Gbox.card : ℝ) := by
        have : ((folnerBox N).filter (fun y => ¬ p2 y)).card + Gbox.card ≤ (folnerBox N).card := by omega
        have hcast : (((folnerBox N).filter (fun y => ¬ p2 y)).card : ℝ) + (Gbox.card : ℝ) ≤
            ((folnerBox N).card : ℝ) := by exact_mod_cast this
        linarith
      have hpos : (0 : ℝ) < ((folnerBox N).card : ℝ) := Nat.cast_pos.mpr (card_folnerBox_pos N)
      have habs_num : |(∑ x ∈ folnerBox N, h (g * x)) - (∑ y ∈ folnerBox N, h y)| ≤
          2 * C * (((folnerBox N).card : ℝ) - (Gbox.card : ℝ)) := by
        rw [hsum_diff]
        have h1 : |∑ x ∈ (folnerBox N).filter (fun x => ¬ p1 x), h (g * x)| ≤
            C * (((folnerBox N).filter (fun x => ¬ p1 x)).card : ℝ) := by
          calc
            |∑ x ∈ (folnerBox N).filter (fun x => ¬ p1 x), h (g * x)|
                ≤ ∑ x ∈ (folnerBox N).filter (fun x => ¬ p1 x), |h (g * x)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ (folnerBox N).filter (fun x => ¬ p1 x), C :=
                  Finset.sum_le_sum fun x _ => hC (g * x)
            _ = C * (((folnerBox N).filter (fun x => ¬ p1 x)).card : ℝ) := by simp [mul_comm]
        have h2 : |∑ y ∈ (folnerBox N).filter (fun y => ¬ p2 y), h y| ≤
            C * (((folnerBox N).filter (fun y => ¬ p2 y)).card : ℝ) := by
          calc
            |∑ y ∈ (folnerBox N).filter (fun y => ¬ p2 y), h y|
                ≤ ∑ y ∈ (folnerBox N).filter (fun y => ¬ p2 y), |h y| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y ∈ (folnerBox N).filter (fun y => ¬ p2 y), C :=
                  Finset.sum_le_sum fun y _ => hC y
            _ = C * (((folnerBox N).filter (fun y => ¬ p2 y)).card : ℝ) := by simp [mul_comm]
        calc
          |(∑ x ∈ (folnerBox N).filter (fun x => ¬ p1 x), h (g * x)) -
              (∑ y ∈ (folnerBox N).filter (fun y => ¬ p2 y), h y)|
              ≤ |∑ x ∈ (folnerBox N).filter (fun x => ¬ p1 x), h (g * x)| +
                |∑ y ∈ (folnerBox N).filter (fun y => ¬ p2 y), h y| := abs_sub _ _
          _ ≤ C * (((folnerBox N).card : ℝ) - (Gbox.card : ℝ)) +
              C * (((folnerBox N).card : ℝ) - (Gbox.card : ℝ)) :=
                add_le_add (h1.trans (mul_le_mul_of_nonneg_left hnot_le1 hC0))
                  (h2.trans (mul_le_mul_of_nonneg_left hnot_le2 hC0))
          _ = 2 * C * (((folnerBox N).card : ℝ) - (Gbox.card : ℝ)) := by ring
      have hcard_diff_le :
          (((folnerBox N).card : ℝ) - (Gbox.card : ℝ)) / ((folnerBox N).card : ℝ) ≤
            (2 * (K : ℝ)) * (1 / ((N : ℝ) + 1)) +
              (2 * (A : ℝ) * (2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (N + 1)) := by
        rw [card_folnerBox, hGbox_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2K_le,
          Nat.cast_sub h2S_le]
        push_cast
        have hM_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
        have h2M_ne : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
        have h3M : (2 : ℝ) ^ (3 * (N + 1)) = (2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1) := by
          rw [← pow_add]; congr 1; omega
        have hS_cast : (S : ℝ) = (A : ℝ) * (2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ K := by
          dsimp only [S, M]
          push_cast
          rw [pow_add]
          ring
        have hM_cast : (M : ℝ) = (N : ℝ) + 1 := by dsimp only [M]; push_cast; ring
        rw [hM_cast, hS_cast, h3M]
        have hpos_den : (0 : ℝ) < ((N : ℝ) + 1) * ((2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1)) := by
          positivity
        rw [div_le_iff₀ hpos_den]
        have hpow_half : ((1 / 2 : ℝ) ^ (N + 1)) * (2 : ℝ) ^ (N + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hKS_nonneg : 0 ≤ (4 : ℝ) * (K : ℝ) * ((A : ℝ) * (2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ K) := by
          positivity
        have hrhs :
            ((2 * (K : ℝ)) * (1 / ((N : ℝ) + 1)) +
              (2 * (A : ℝ) * (2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (N + 1))) *
            (((N : ℝ) + 1) * ((2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1))) =
            2 * (K : ℝ) * ((2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1)) +
              2 * ((A : ℝ) * (2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ K) * ((N : ℝ) + 1) := by
          have h1 : (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = 1 := one_div_mul_cancel hM_ne
          calc
            ((2 * (K : ℝ)) * (1 / ((N : ℝ) + 1)) +
              (2 * (A : ℝ) * (2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (N + 1))) *
            (((N : ℝ) + 1) * ((2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1)))
                = 2 * (K : ℝ) * ((1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1)) *
                    ((2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1)) +
                  2 * (A : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ (2 * (N + 1)) * ((N : ℝ) + 1) *
                    (((1 / 2 : ℝ) ^ (N + 1)) * (2 : ℝ) ^ (N + 1)) := by ring
            _ = 2 * (K : ℝ) * ((2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ (N + 1)) +
                  2 * ((A : ℝ) * (2 : ℝ) ^ (2 * (N + 1)) * (2 : ℝ) ^ K) * ((N : ℝ) + 1) := by
                  rw [h1, hpow_half]; ring
        rw [hrhs]
        linarith
      rw [Real.norm_eq_abs, avg, avg, ← sub_div, abs_div, abs_of_pos hpos]
      calc
        |(∑ x ∈ folnerBox N, h (g * x)) - ∑ x ∈ folnerBox N, h x| / ((folnerBox N).card : ℝ)
            ≤ (2 * C * (((folnerBox N).card : ℝ) - (Gbox.card : ℝ))) / ((folnerBox N).card : ℝ) :=
              div_le_div_of_nonneg_right habs_num hpos.le
        _ = 2 * C * ((((folnerBox N).card : ℝ) - (Gbox.card : ℝ)) / ((folnerBox N).card : ℝ)) := by
              ring
        _ ≤ 2 * C * ((2 * (K : ℝ)) * (1 / ((N : ℝ) + 1)) +
              (2 * (A : ℝ) * (2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (N + 1))) :=
              mul_le_mul_of_nonneg_left hcard_diff_le (by linarith)
    have hzero : Tendsto
        (fun N : ℕ => 2 * C * ((2 * (K : ℝ)) * (1 / ((N : ℝ) + 1)) +
          (2 * (A : ℝ) * (2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ (N + 1))))
        atTop (𝓝 0) := by
      have ht1 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa using ((ht1.const_mul (2 * (K : ℝ))).add
        (ht2.const_mul (2 * (A : ℝ) * (2 : ℝ) ^ K))).const_mul (2 * C)
    exact squeeze_zero_norm' hbound hzero
  have hb_shift : Bdd (fun x => h (g * x)) := ⟨C, fun x => hC (g * x)⟩
  have h1 : Tendsto (fun N => avg N (fun x => h (g * x)) - avg N h) (↑U : Filter ℕ)
      (𝓝 (lam (fun x => h (g * x)) - lam h)) :=
    (tendsto_lam hb_shift).sub (tendsto_lam ⟨C, hC⟩)
  have h2 : Tendsto (fun N => avg N (fun x => h (g * x)) - avg N h) (↑U : Filter ℕ) (𝓝 0) :=
    hdiff_tend.mono_left (Ultrafilter.of_le atTop)
  have heq : lam (fun x => h (g * x)) - lam h = 0 := tendsto_nhds_unique h1 h2
  linarith

private noncomputable def fA (g : BS) : ℝ := by
  classical
  exact if ∃ k : ℤ, g.x = (k : ℚ) * (2 : ℚ) ^ g.n then 1 else 0

private lemma fA_bdd : Bdd fA := by
  refine ⟨1, fun x => ?_⟩
  classical
  dsimp only [fA]
  split_ifs <;> norm_num

private lemma lam_fA : lam fA = 1 := by
  have havg : (fun N => avg N fA) = fun _ => (1 : ℝ) := by
    funext N
    have hmem : ∀ x ∈ folnerBox N, fA x = 1 := by
      intro x hx
      classical
      dsimp only [folnerBox] at hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨⟨n, u⟩, _, rfl⟩
      dsimp only [fA, mkA]
      rw [if_pos ⟨u, rfl⟩]
    have hsum : ∑ x ∈ folnerBox N, fA x = ((folnerBox N).card : ℝ) := by
      rw [Finset.sum_congr rfl hmem]
      simp
    have hne : ((folnerBox N).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (card_folnerBox_pos N))
    rw [avg, hsum, div_self hne]
  exact tendsto_nhds_unique (tendsto_lam fA_bdd)
    (by simpa only [havg] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) (↑U) (𝓝 1)))

private def g01 : BS := ⟨0, 1, ⟨0, 0, by simp⟩⟩
private def gm11 : BS := ⟨-1, 1, ⟨0, -1, by simp⟩⟩

private lemma fA_decomp (g : BS) : fA g = fA (g * g01) + fA (g * gm11) := by
  classical
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have h2pow : (2 : ℚ) ^ g.n ≠ 0 := zpow_ne_zero _ h2ne
  have hg1_iff : (∃ k : ℤ, (g * g01).x = (k : ℚ) * (2 : ℚ) ^ (g * g01).n) ↔
      ∃ k : ℤ, g.x = ((2 * k : ℤ) : ℚ) * (2 : ℚ) ^ g.n := by
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · change g.x + (2 : ℚ) ^ g.n * 0 = (k : ℚ) * (2 : ℚ) ^ (g.n + 1) at hk
      rw [zpow_add₀ h2ne, zpow_one] at hk
      push_cast
      linarith
    · change g.x + (2 : ℚ) ^ g.n * 0 = (k : ℚ) * (2 : ℚ) ^ (g.n + 1)
      rw [zpow_add₀ h2ne, zpow_one]
      push_cast at hk
      linarith
  have hg2_iff : (∃ k : ℤ, (g * gm11).x = (k : ℚ) * (2 : ℚ) ^ (g * gm11).n) ↔
      ∃ k : ℤ, g.x = ((2 * k + 1 : ℤ) : ℚ) * (2 : ℚ) ^ g.n := by
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · change g.x + (2 : ℚ) ^ g.n * (-1) = (k : ℚ) * (2 : ℚ) ^ (g.n + 1) at hk
      rw [zpow_add₀ h2ne, zpow_one] at hk
      push_cast
      linarith
    · change g.x + (2 : ℚ) ^ g.n * (-1) = (k : ℚ) * (2 : ℚ) ^ (g.n + 1)
      rw [zpow_add₀ h2ne, zpow_one]
      push_cast at hk
      linarith
  dsimp only [fA]
  by_cases hm : ∃ m : ℤ, g.x = (m : ℚ) * (2 : ℚ) ^ g.n
  · rcases hm with ⟨m, hm_eq⟩
    rw [if_pos ⟨m, hm_eq⟩]
    by_cases heven : m % 2 = 0
    · have h1 : ∃ k : ℤ, (g * g01).x = (k : ℚ) * (2 : ℚ) ^ (g * g01).n :=
        hg1_iff.mpr ⟨m / 2, by rw [hm_eq]; congr 1; exact_mod_cast (by omega : m = 2 * (m / 2))⟩
      have h2 : ¬ ∃ k : ℤ, (g * gm11).x = (k : ℚ) * (2 : ℚ) ^ (g * gm11).n := by
        intro h
        rcases hg2_iff.mp h with ⟨k, hk⟩
        have hq : (m : ℚ) = ((2 * k + 1 : ℤ) : ℚ) := mul_right_cancel₀ h2pow (hm_eq.symm.trans hk)
        have hi : m = 2 * k + 1 := Int.cast_injective hq
        omega
      rw [if_pos h1, if_neg h2]
      norm_num
    · have h1 : ¬ ∃ k : ℤ, (g * g01).x = (k : ℚ) * (2 : ℚ) ^ (g * g01).n := by
        intro h
        rcases hg1_iff.mp h with ⟨k, hk⟩
        have hq : (m : ℚ) = ((2 * k : ℤ) : ℚ) := mul_right_cancel₀ h2pow (hm_eq.symm.trans hk)
        have hi : m = 2 * k := Int.cast_injective hq
        omega
      have h2 : ∃ k : ℤ, (g * gm11).x = (k : ℚ) * (2 : ℚ) ^ (g * gm11).n :=
        hg2_iff.mpr ⟨m / 2, by rw [hm_eq]; congr 1; exact_mod_cast (by omega : m = 2 * (m / 2) + 1)⟩
      rw [if_neg h1, if_pos h2]
      norm_num
  · have h1 : ¬ ∃ k : ℤ, (g * g01).x = (k : ℚ) * (2 : ℚ) ^ (g * g01).n := by
      intro h; rcases hg1_iff.mp h with ⟨k, hk⟩; exact hm ⟨2 * k, hk⟩
    have h2 : ¬ ∃ k : ℤ, (g * gm11).x = (k : ℚ) * (2 : ℚ) ^ (g * gm11).n := by
      intro h; rcases hg2_iff.mp h with ⟨k, hk⟩; exact hm ⟨2 * k + 1, hk⟩
    rw [if_neg hm, if_neg h1, if_neg h2]
    norm_num

end OMA.S_mo_86468.DisproofAux

open OMA.S_mo_86468.DisproofAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86468.main) := by
  intro hmain
  obtain ⟨ρ, hρ_mean, hρ_rinv, hρ_max⟩ :=
    hmain BS ⟨lam, lam_isMean, lam_isLeftInv⟩ fA fA_bdd lam lam_isMean lam_isLeftInv
  have hρ_fA : ρ fA = 0 := by
    have hbdd1 : Bdd (fun x => fA (x * g01)) := ⟨1, fun x => by
      classical
      dsimp only [fA]
      split_ifs <;> norm_num⟩
    have hbdd2 : Bdd (fun x => fA (x * gm11)) := ⟨1, fun x => by
      classical
      dsimp only [fA]
      split_ifs <;> norm_num⟩
    have hfeq : fA = (fun x => fA (x * g01)) + (fun x => fA (x * gm11)) :=
      funext fA_decomp
    have hadd : ρ fA = ρ (fun x => fA (x * g01)) + ρ (fun x => fA (x * gm11)) := by
      conv_lhs => rw [hfeq]
      exact hρ_mean.1 _ _ hbdd1 hbdd2
    rw [hρ_rinv g01 fA fA_bdd, hρ_rinv gm11 fA fA_bdd] at hadd
    linarith
  have hPhi_ρ : Phi fA lam ρ = 0 := by
    have hzero_fn : (fun y : BS => ρ (fun x => fA (x * y))) = (0 : ℝ) • (1 : BS → ℝ) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, zero_mul]
      rw [hρ_rinv y fA fA_bdd, hρ_fA]
    rw [Phi, hzero_fn, lam_isMean.2.1 0 1 ⟨1, fun _ => by simp⟩, zero_mul]
  let μ : (BS → ℝ) → ℝ := fun h => h 1
  have hμ_mean : IsMean μ :=
    ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h0 => h0 1, rfl⟩
  have hPhi_μ : Phi fA lam μ = 1 := by
    have hfn : (fun y : BS => μ (fun x => fA (x * y))) = fA := by
      funext y
      simp [μ]
    rw [Phi, hfn, lam_fA]
  have hle := hρ_max μ hμ_mean
  linarith
