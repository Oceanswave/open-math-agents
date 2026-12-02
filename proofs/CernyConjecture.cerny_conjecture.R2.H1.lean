import OMAReductions.R_CernyConjecture_cerny_conjecture_R2
import Mathlib

-- Credit: @Oceanswave

/-!
Kari's `(n - 1)^2` synchronizing word length bound for Eulerian synchronizing automata
(`CernyConjecture.cerny_conjecture.R2.H1`).
-/

namespace OMA.P_CernyConjecture_cerny_conjecture_R2_H1

open Classical

/-- In an Eulerian automaton where every state has in-degree `|α|`, summing `|S a⁻¹|`
over all letters `a : α` yields `|α| * |S|`. -/
private lemma avg_step {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (heul : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (S : Set σ) :
    ∑ a : α, Nat.card {q : σ // M.step q a ∈ S} = Fintype.card α * Nat.card S := by
  have h1 : ∀ a : α, Nat.card {q : σ // M.step q a ∈ S} =
      ∑ q : σ, if M.step q a ∈ S then (1 : ℕ) else 0 := fun a => by
    have h : Nat.card {q : σ // M.step q a ∈ S} = Fintype.card {q : σ // M.step q a ∈ S} :=
      Nat.card_eq_fintype_card
    rw [Fintype.card_subtype, Finset.card_filter] at h
    convert h
  have h2 : ∀ r : σ, (∑ t : σ × α, if M.step t.1 t.2 = r then (1 : ℕ) else 0) =
      Fintype.card α := fun r => by
    have hr := heul r
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] at hr
    convert hr
  have h3 : Nat.card S = ∑ r : σ, if r ∈ S then (1 : ℕ) else 0 := by
    have h : Nat.card S = Fintype.card {r : σ // r ∈ S} := Nat.card_eq_fintype_card
    rw [Fintype.card_subtype, Finset.card_filter] at h
    convert h
  calc
    ∑ a : α, Nat.card {q : σ // M.step q a ∈ S}
        = ∑ a : α, ∑ q : σ, if M.step q a ∈ S then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun a _ => h1 a
    _ = ∑ t : σ × α, if M.step t.1 t.2 ∈ S then (1 : ℕ) else 0 :=
          (Fintype.sum_prod_type_right' (f := fun q a => if M.step q a ∈ S then (1 : ℕ) else 0)).symm
    _ = ∑ t : σ × α, ∑ r : σ,
          if M.step t.1 t.2 = r then (if r ∈ S then (1 : ℕ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          convert (Fintype.sum_ite_eq (M.step t.1 t.2) (fun r => if r ∈ S then (1 : ℕ) else 0)).symm
    _ = ∑ r : σ, ∑ t : σ × α,
          if M.step t.1 t.2 = r then (if r ∈ S then (1 : ℕ) else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ r : σ, if r ∈ S then Fintype.card α else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r ∈ S
          · simp only [if_pos hr]
            convert h2 r
          · simp only [if_neg hr, ite_self, Finset.sum_const_zero]
    _ = ∑ r : σ, Fintype.card α * (if r ∈ S then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
    _ = Fintype.card α * ∑ r : σ, if r ∈ S then (1 : ℕ) else 0 :=
          (Finset.mul_sum _ _ _).symm
    _ = Fintype.card α * Nat.card S := by rw [h3]

/-- Averaging identity over all words of length `m` in an Eulerian automaton. -/
private lemma avg_words {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (heul : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (m : ℕ) (S : Set σ) :
    ∑ v : Fin m → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
      Fintype.card α ^ m * Nat.card S := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, DFA.evalFrom_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, pow_zero, smul_eq_mul, one_mul]
  | succ m ih =>
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => α)
    have hsplit :
        ∑ v : Fin (m + 1) → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
          ∑ p : α × (Fin m → α),
            Nat.card {q : σ // M.step q p.1 ∈ {x : σ | M.evalFrom x (List.ofFn p.2) ∈ S}} := by
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      have hlist : List.ofFn (e p) = p.1 :: List.ofFn p.2 := by
        rw [List.ofFn_succ]
        simp [e]
      simp only [hlist, DFA.evalFrom_cons, Set.mem_ofPred_eq]
    rw [hsplit]
    rw [Fintype.sum_prod_type_right'
      (f := fun a u => Nat.card {q : σ // M.step q a ∈ {x : σ | M.evalFrom x (List.ofFn u) ∈ S}})]
    have hstep :
        ∑ u : Fin m → α,
            ∑ a : α, Nat.card {q : σ // M.step q a ∈ {x : σ | M.evalFrom x (List.ofFn u) ∈ S}} =
          ∑ u : Fin m → α, Fintype.card α * Nat.card {q : σ // M.evalFrom q (List.ofFn u) ∈ S} := by
      refine Finset.sum_congr rfl fun u _ => ?_
      exact avg_step M heul {x : σ | M.evalFrom x (List.ofFn u) ∈ S}
    rw [hstep, ← Finset.mul_sum, ih]
    ring

/-- Ascending chain lemma: if `∑ q, f (M.evalFrom q w) = 0` for all words `w` of length at most
`|σ| - 1`, then it vanishes for all words `w`. -/
private lemma chain_lemma {α σ : Type} [Fintype σ] (M : DFA α σ) (f : σ → ℚ)
    (h0 : ∀ w : List α, w.length ≤ Fintype.card σ - 1 → ∑ q : σ, f (M.evalFrom q w) = 0) :
    ∀ w : List α, ∑ q : σ, f (M.evalFrom q w) = 0 := by
  by_cases hσ : Nonempty σ
  swap
  · intro w
    have hEmpty : (Finset.univ : Finset σ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q _
      exact hσ ⟨q⟩
    simp [hEmpty]
  by_cases hf : f = 0
  · intro w
    simp [hf]
  obtain ⟨q₀⟩ := hσ
  let φ : (σ → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun g => ∑ q : σ, g q
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    let g₀ : σ → ℚ := fun q => if q = q₀ then 1 else 0
    have hmem : φ g₀ ∈ LinearMap.range φ := ⟨g₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hval : φ g₀ = 1 := by
      change ∑ q : σ, (if q = q₀ then (1 : ℚ) else 0) = 1
      convert Fintype.sum_ite_eq' q₀ (fun _ => (1 : ℚ))
    linarith
  have hrange_pos : 1 ≤ Module.finrank ℚ (LinearMap.range φ) :=
    Submodule.one_le_finrank_iff.mpr hrange_ne
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_fintype_fun_eq_card ℚ] at hrn
  have hker_dim : Module.finrank ℚ (LinearMap.ker φ) ≤ Fintype.card σ - 1 := by omega
  let T (a : α) : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) :=
    { toFun := fun g q => g (M.step q a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let act (w : List α) (g : σ → ℚ) : σ → ℚ := fun q => g (M.evalFrom q w)
  let W (k : ℕ) : Submodule ℚ (σ → ℚ) :=
    Submodule.span ℚ {g : σ → ℚ | ∃ w : List α, w.length ≤ k ∧ g = act w f}
  have hmono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono fun g ⟨w, hw, hg⟩ => ⟨w, by omega, hg⟩
  have hstep : ∀ k (a : α), (W k).map (T a) ≤ W (k + 1) := by
    intro k a
    rw [Submodule.map_span_le]
    rintro g ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨a :: w, by simp only [List.length_cons]; omega, rfl⟩
  have hker : ∀ k ≤ Fintype.card σ - 1, W k ≤ LinearMap.ker φ := by
    intro k hk
    rw [Submodule.span_le]
    rintro g ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact h0 w (hw.trans hk)
  have hstab : ∃ k < Fintype.card σ - 1, W k = W (k + 1) := by
    by_contra h
    push Not at h
    have hlt : ∀ j < Fintype.card σ - 1, W j < W (j + 1) := fun j hj =>
      lt_of_le_of_ne (hmono j) (h j hj)
    have hdim : ∀ k ≤ Fintype.card σ - 1, k + 1 ≤ Module.finrank ℚ (W k) := by
      intro k hk
      induction k with
      | zero =>
        have hne : W 0 ≠ ⊥ := by
          intro hbot
          have hf0 : f ∈ W 0 := Submodule.subset_span ⟨[], by simp, rfl⟩
          rw [hbot, Submodule.mem_bot] at hf0
          exact hf hf0
        exact Submodule.one_le_finrank_iff.mpr hne
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := Submodule.finrank_lt_finrank_of_lt (hlt k (by omega))
        omega
    have htop := hdim (Fintype.card σ - 1) le_rfl
    have hle := Submodule.finrank_mono (hker (Fintype.card σ - 1) le_rfl)
    omega
  obtain ⟨k, hk_lt, heq⟩ := hstab
  have hmem_all : ∀ w : List α, act w f ∈ W k := by
    intro w
    induction w with
    | nil =>
      exact Submodule.subset_span ⟨[], Nat.zero_le k, rfl⟩
    | cons a w ih =>
      have hmap : T a (act w f) ∈ (W k).map (T a) := Submodule.mem_map_of_mem ih
      have hle_map : (W k).map (T a) ≤ W (k + 1) := hstep k a
      rw [← heq] at hle_map
      exact hle_map hmap
  intro w
  have hwk : act w f ∈ LinearMap.ker φ := hker k (by omega) (hmem_all w)
  exact LinearMap.mem_ker.mp hwk

private lemma pairing_eq {α σ : Type} [Fintype σ] (M : DFA α σ) (S : Set σ) (w : List α) :
    ∑ q : σ, ((if M.evalFrom q w ∈ S then (Fintype.card σ : ℚ) else 0) - Nat.card S) =
      Fintype.card σ * ((Nat.card {q : σ // M.evalFrom q w ∈ S} : ℚ) - Nat.card S) := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul, add_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  ring

/-- Expansion lemma: every nonempty proper subset `S` of states in a synchronizing Eulerian
automaton expands strictly under some word of length at most `|σ| - 1`. -/
private lemma expand_step {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (hsync : M.IsSynchronizing)
    (heul : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (S : Set σ) (hne : S.Nonempty) (hproper : S ≠ Set.univ) :
    ∃ w : List α, w.length ≤ Fintype.card σ - 1 ∧
      Nat.card S < Nat.card {q : σ // M.evalFrom q w ∈ S} := by
  by_contra hcon
  push Not at hcon
  set n := Fintype.card σ
  set s := Nat.card S
  have heq_card : ∀ w : List α, w.length ≤ n - 1 →
      Nat.card {q : σ // M.evalFrom q w ∈ S} = s := by
    intro w hw
    have hsum := avg_words M heul w.length S
    have hle : ∀ v : Fin w.length → α,
        Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} ≤ s := fun v =>
      hcon (List.ofFn v) (by simpa [List.length_ofFn] using hw)
    have hconst : ∑ _v : Fin w.length → α, s = Fintype.card α ^ w.length * s := by
      simp [Finset.card_univ]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).mp (hsum.trans hconst.symm)
    have hget := hall (fun i => w.get i) (Finset.mem_univ _)
    simpa [List.ofFn_get] using hget
  let f : σ → ℚ := fun q => (if q ∈ S then (n : ℚ) else 0) - s
  have hvanish : ∀ w : List α, ∑ q : σ, f (M.evalFrom q w) = 0 :=
    chain_lemma M f (fun w hw => by
      simp only [f]
      rw [pairing_eq, heq_card w hw, sub_self, mul_zero])
  obtain ⟨r, z, hreset⟩ := hsync
  have hr := hvanish r
  simp only [f, hreset, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  have hspos : 0 < s := by
    have : Nonempty S := hne.to_subtype
    exact Nat.card_pos
  have hslt : s < n := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem S).mp hproper
    have hs_eq : s = Fintype.card S := Nat.card_eq_fintype_card
    rw [hs_eq]
    exact Fintype.card_subtype_lt (p := fun q => q ∈ S) hx
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (hspos.trans hslt)
  split_ifs at hr with hz
  · have : (s : ℚ) < n := by exact_mod_cast hslt
    nlinarith
  · have : (0 : ℚ) < s := by exact_mod_cast hspos
    nlinarith

/-- Iterating the expansion property at most `|σ| - 1` times yields a synchronizing word of
length at most `(|σ| - 1)^2`. -/
private lemma iterate_expand {α σ : Type} [Fintype σ] (M : DFA α σ)
    (hsync : M.IsSynchronizing)
    (hexpand : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ u : List α, u.length ≤ Fintype.card σ - 1 ∧
        Nat.card S < Nat.card {q : σ // M.evalFrom q u ∈ S}) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨_, q₀, _⟩ := hsync
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨q₀⟩
  have hiter : ∀ k : ℕ, ∃ w : List α, w.length ≤ k * (Fintype.card σ - 1) ∧
      min (Fintype.card σ) (k + 1) ≤ Nat.card {q : σ // M.evalFrom q w = q₀} := by
    intro k
    induction k with
    | zero =>
      refine ⟨[], by simp, ?_⟩
      have h1 : Nat.card {q : σ // M.evalFrom q ([] : List α) = q₀} = 1 := by
        have heq : {q : σ // M.evalFrom q ([] : List α) = q₀} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨q₀, rfl⟩
            left_inv := fun ⟨_, hq⟩ => Subtype.ext hq.symm
            right_inv := fun () => rfl }
        rw [Nat.card_congr heq, Nat.card_unique]
      rw [h1]
      exact min_le_right _ _
    | succ k ih =>
      obtain ⟨w, hwlen, hwcard⟩ := ih
      let S : Set σ := {q : σ | M.evalFrom q w = q₀}
      by_cases huniv : S = Set.univ
      · refine ⟨w, hwlen.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)), ?_⟩
        have hfull : Nat.card {q : σ // M.evalFrom q w = q₀} = Fintype.card σ := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ]
          congr 1
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro ((Set.ext_iff.mp huniv q).mpr trivial)
        rw [hfull]
        exact min_le_left _ _
      · have hne : S.Nonempty := by
          by_contra hempty
          have h0 : Nat.card {q : σ // M.evalFrom q w = q₀} = 0 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_empty]
            congr 1
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            rw [Finset.mem_filter] at hq
            exact hempty ⟨q, hq.2⟩
          have hmin_pos : 0 < min (Fintype.card σ) (k + 1) := lt_min hpos (Nat.succ_pos k)
          omega
        obtain ⟨u, hulen, hucard⟩ := hexpand S hne huniv
        refine ⟨u ++ w, ?_, ?_⟩
        · rw [List.length_append]
          have hmul :
              (k + 1) * (Fintype.card σ - 1) =
                (Fintype.card σ - 1) + k * (Fintype.card σ - 1) := by
            ring
          omega
        · have hcard_pre : Nat.card {q : σ // M.evalFrom q (u ++ w) = q₀} =
              Nat.card {q : σ // M.evalFrom q u ∈ S} :=
            Nat.card_congr (Equiv.subtypeEquivRight fun q => by
              simp only [DFA.evalFrom_of_append, S, Set.mem_ofPred_eq])
          have hcard_S : Nat.card S = Nat.card {q : σ // M.evalFrom q w = q₀} := rfl
          rw [hcard_pre]
          rcases le_total (Fintype.card σ) (k + 1) with hle | hle
          · rw [min_eq_left hle] at hwcard
            exact (min_le_left _ _).trans (hwcard.trans (hcard_S ▸ hucard).le)
          · rw [min_eq_right hle] at hwcard
            exact (min_le_right _ _).trans (by omega)
  obtain ⟨w, hwlen, hwcard⟩ := hiter (Fintype.card σ - 1)
  rw [Nat.sub_add_cancel hpos, min_self] at hwcard
  refine ⟨w, ⟨q₀, fun q => ?_⟩, by simpa only [sq] using hwlen⟩
  by_contra hne
  have hlt := Fintype.card_subtype_lt (p := fun x : σ => M.evalFrom x w = q₀) hne
  rw [Nat.card_eq_fintype_card] at hwcard
  omega

end OMA.P_CernyConjecture_cerny_conjecture_R2_H1

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2.H1 := by
  intro α σ _ _ M hsync heul
  exact OMA.P_CernyConjecture_cerny_conjecture_R2_H1.iterate_expand M hsync
    (OMA.P_CernyConjecture_cerny_conjecture_R2_H1.expand_step M hsync heul)
