import OMAStatements.S_arxiv_2611_19679
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2611.19679`: The collision-time optimality principle along the prediction

Suppose `(s, x)` lies in `transversalDomain Z T` with first-contact time `c < T`, so `c` is the
least root of `(Z s x ·).1` in `[s, T]` and `(Z s x c).2 < 0`.
1. Since `c < T` and `c` is minimal among roots in `[s, T]`, `c` is also the least element of
   `insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}`, so `ttc Z T s x = c - s`.
2. For any `0 ≤ k < c - s`, we have `s ≤ s + k < c < T`. By continuity of `r ↦ (Z s x r).1` on
   `[s, s + k]` and the initial condition `(Z s x s).1 = x.1 > 0`, the intermediate value theorem
   (`intermediate_value_Icc'`) forces `(Z s x (s + k)).1 > 0` (otherwise there would be a root in
   `[s, s + k]`, contradicting minimality of `c`).
3. By the cocycle property `Z (s + k) (Z s x (s + k)) u = Z s x u` on `[s + k, T] ⊆ [0, T + 1]`,
   `c` remains the transversal first-contact time from `(s + k, Z s x (s + k))`. Hence
   `transversalDomain Z T (s + k) (Z s x (s + k))` holds and
   `ttc Z T (s + k) (Z s x (s + k)) = c - (s + k) = ttc Z T s x - k`.
-/

namespace OMA.S_arxiv_2611_19679.ProofAux

private lemma ttc_eq_of_firstContact (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ)
    (hc : firstContact Z T s x c) : ttc Z T s x = c - s := by
  rcases hc with ⟨hleast, hcT, hc2⟩
  have hleast' : IsLeast
      (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) c := by
    refine ⟨Set.mem_insert_of_mem T ⟨hleast.1.1, hleast.1.2, hc2⟩, fun r hr => ?_⟩
    rcases Set.mem_insert_iff.1 hr with rfl | ⟨hrIcc, hr1, _⟩
    · exact hcT.le
    · exact hleast.2 ⟨hrIcc, hr1⟩
  unfold ttc
  rw [hleast'.csInf_eq]

private lemma main_proof : ∀ (Z : Prediction) (T : ℝ),
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ x, Z s x s = x) →
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ (x : State) (r : ℝ), r ∈ Set.Icc 0 (T + 1) →
      ∀ u ∈ Set.Icc 0 (T + 1), Z r (Z s x r) u = Z s x u) →
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ x,
      ContinuousOn (fun r => (Z s x r).1) (Set.Icc 0 (T + 1))) →
    ∀ s x, transversalDomain Z T s x → ∀ k, 0 ≤ k → k < ttc Z T s x →
    transversalDomain Z T (s + k) (Z s x (s + k)) ∧
      ttc Z T (s + k) (Z s x (s + k)) = ttc Z T s x - k := by
  intro Z T hinit hcocycle hcont s x hs_dom k hk0 hk_lt
  rcases hs_dom with ⟨hs0, hsT, hx1, c, hc⟩
  have httc : ttc Z T s x = c - s := ttc_eq_of_firstContact Z T s x c hc
  have hsk_lt_c : s + k < c := by linarith
  have hs_mem : s ∈ Set.Icc 0 (T + 1) := ⟨hs0, by linarith⟩
  have hsk_0 : 0 ≤ s + k := by linarith
  have hsk_T : s + k < T := by linarith [hc.2.1]
  have hsk_mem : s + k ∈ Set.Icc 0 (T + 1) := ⟨hsk_0, by linarith⟩
  have hc_mem : c ∈ Set.Icc 0 (T + 1) := ⟨by linarith, by linarith [hc.2.1]⟩
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hnot
    have hle0 : (Z s x (s + k)).1 ≤ 0 := not_lt.1 hnot
    have hsub : Set.Icc s (s + k) ⊆ Set.Icc 0 (T + 1) := by
      intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hcont_sub : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s hs_mem x).mono hsub
    have h0_mem : (0 : ℝ) ∈ Set.Icc ((Z s x (s + k)).1) ((Z s x s).1) := by
      rw [hinit s hs_mem x]
      exact ⟨hle0, hx1.le⟩
    obtain ⟨r, hrIcc, hr0⟩ :=
      intermediate_value_Icc' (by linarith : s ≤ s + k) hcont_sub h0_mem
    have hr_mem : r ∈ {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0} :=
      ⟨⟨hrIcc.1, by linarith [hrIcc.2]⟩, hr0⟩
    have hc_le_r : c ≤ r := hc.1.2 hr_mem
    linarith [hrIcc.2]
  have hc' : firstContact Z T (s + k) (Z s x (s + k)) c := by
    have hZc : Z (s + k) (Z s x (s + k)) c = Z s x c :=
      hcocycle s hs_mem x (s + k) hsk_mem c hc_mem
    refine ⟨⟨⟨⟨hsk_lt_c.le, hc.2.1.le⟩, ?_⟩, ?_⟩, hc.2.1, ?_⟩
    · rw [hZc]
      exact hc.1.1.2
    · rintro r ⟨hrIcc, hr1⟩
      have hr_mem : r ∈ Set.Icc 0 (T + 1) :=
        ⟨by linarith [hrIcc.1], by linarith [hrIcc.2]⟩
      have hZr : Z (s + k) (Z s x (s + k)) r = Z s x r :=
        hcocycle s hs_mem x (s + k) hsk_mem r hr_mem
      rw [hZr] at hr1
      exact hc.1.2 ⟨⟨by linarith [hrIcc.1], hrIcc.2⟩, hr1⟩
    · rw [hZc]
      exact hc.2.2
  refine ⟨⟨hsk_0, hsk_T, hpos, c, hc'⟩, ?_⟩
  rw [ttc_eq_of_firstContact Z T (s + k) (Z s x (s + k)) c hc', httc]
  ring

end OMA.S_arxiv_2611_19679.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main :=
  OMA.S_arxiv_2611_19679.ProofAux.main_proof
