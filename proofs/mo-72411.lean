import OMAStatements.S_mo_72411

-- Credit: @Oceanswave

/-!
# Ramsey upper bound on labelled red-blue colorings (MathOverflow 72411)

By the Erdős–Szekeres induction on `i + j`, any simple graph on a vertex set of size
at least `(i + j).choose i` contains either an `(i + 1)`-clique or a `(j + 1)`-clique
in its complement. Consequently `count i j n = 0` for all `n ≥ (i + j).choose i`.
Since `R = (i + j).choose i ≥ 1`, the infinite sum `∑' n, count i j (n + 1)` reduces
to the finite sum over `n ∈ Finset.range (R - 1)`, and each `count i j m` is bounded
above by the total number `2 ^ m.choose 2` of labelled simple graphs on `Fin m` via
the injection `G ↦ G.edgeFinset` into `(⊤ : SimpleGraph (Fin m)).edgeFinset.powerset`.
-/

namespace OMA.P_mo_72411

open OMA.S_mo_72411

private lemma ramsey_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (s i j : ℕ), i + j = s → ∀ S : Finset V, (i + j).choose i ≤ S.card →
      (∃ t, t ⊆ S ∧ G.IsNClique (i + 1) t) ∨ (∃ t, t ⊆ S ∧ Gᶜ.IsNClique (j + 1) t) := by
  classical
  intro s
  induction s with
  | zero =>
    intro i j hij S hS
    have hi : i = 0 := by omega
    subst hi
    have hpos : 0 < S.card := by
      have : (0 + j).choose 0 = 1 := Nat.choose_zero_right _
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, G.isNClique_singleton.mpr rfl⟩
  | succ s ih =>
    intro i j hij S hS
    rcases i with _ | i
    · have hpos : 0 < S.card := by
        have : (0 + j).choose 0 = 1 := Nat.choose_zero_right _
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, G.isNClique_singleton.mpr rfl⟩
    · rcases j with _ | j
      · have hpos : 0 < S.card := by
          have : (i + 1 + 0).choose (i + 1) = 1 := Nat.choose_self _
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, Gᶜ.isNClique_singleton.mpr rfl⟩
      · have hpascal : (i + 1 + (j + 1)).choose (i + 1) =
            (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
          have h1 : i + 1 + (j + 1) = (i + j + 1) + 1 := by omega
          have h2 : i + (j + 1) = i + j + 1 := by omega
          have h3 : i + 1 + j = i + j + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ']
        have hc1 : 0 < (i + (j + 1)).choose i := Nat.choose_pos (by omega)
        have hc2 : 0 < (i + 1 + j).choose (i + 1) := Nat.choose_pos (by omega)
        have hpos : 0 < S.card := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        let A := (S.erase v).filter (G.Adj v)
        let B := (S.erase v).filter (fun w => ¬ G.Adj v w)
        have hAB : A.card + B.card = (S.erase v).card :=
          Finset.card_filter_add_card_filter_not (s := S.erase v) (p := G.Adj v)
        have herase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
        have hchoice : (i + (j + 1)).choose i ≤ A.card ∨ (i + 1 + j).choose (i + 1) ≤ B.card := by
          omega
        rcases hchoice with hA | hB
        · rcases ih i (j + 1) (by omega) A hA with ⟨t, htA, ht_cl⟩ | ⟨t, htA, ht_cl⟩
          · left
            have hv_not_t : v ∉ t := fun hvt =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (htA hvt)).1).1 rfl
            refine ⟨insert v t, Finset.insert_subset hv
              (htA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))), ?_⟩
            rw [SimpleGraph.isNClique_iff] at ht_cl ⊢
            refine ⟨?_, by rw [Finset.card_insert_of_notMem hv_not_t, ht_cl.2]⟩
            rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            exact ⟨ht_cl.1, fun w hw _ => (Finset.mem_filter.mp (htA (Finset.mem_coe.mp hw))).2⟩
          · right
            exact ⟨t, htA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), ht_cl⟩
        · rcases ih (i + 1) j (by omega) B hB with ⟨t, htB, ht_cl⟩ | ⟨t, htB, ht_cl⟩
          · left
            exact ⟨t, htB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), ht_cl⟩
          · right
            have hv_not_t : v ∉ t := fun hvt =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (htB hvt)).1).1 rfl
            refine ⟨insert v t, Finset.insert_subset hv
              (htB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))), ?_⟩
            rw [SimpleGraph.isNClique_iff] at ht_cl ⊢
            refine ⟨?_, by rw [Finset.card_insert_of_notMem hv_not_t, ht_cl.2]⟩
            rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            refine ⟨ht_cl.1, fun w hw hne => ?_⟩
            rw [SimpleGraph.compl_adj]
            exact ⟨hne, (Finset.mem_filter.mp (htB (Finset.mem_coe.mp hw))).2⟩

private lemma count_eq_zero (i j n : ℕ) (hn : (i + j).choose i ≤ n) :
    count i j n = 0 := by
  unfold count
  have hemp : {G : SimpleGraph (Fin n) |
      (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
        (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
    ext G
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hG, _, hGc⟩
    have hcard : (i + j).choose i ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa using hn
    rcases ramsey_aux G (i + j) i j rfl Finset.univ hcard with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · exact hG t ht
    · exact hGc t ht
  rw [hemp, Set.ncard_empty _]

private lemma count_le_pow (i j m : ℕ) : count i j m ≤ 2 ^ m.choose 2 := by
  classical
  let S : Set (SimpleGraph (Fin m)) :=
    {G : SimpleGraph (Fin m) |
      (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
        (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)}
  let φ : SimpleGraph (Fin m) → Finset (Sym2 (Fin m)) := fun G => G.edgeFinset
  have hφ_inj : Function.Injective φ := fun _ _ h => SimpleGraph.edgeFinset_inj.mp h
  have hsub : φ '' S ⊆ ((⊤ : SimpleGraph (Fin m)).edgeFinset.powerset : Set _) := by
    rintro _ ⟨G, _, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    exact SimpleGraph.edgeFinset_mono le_top
  calc
    count i j m = S.ncard := rfl
    _ = (φ '' S).ncard := (Set.ncard_image_of_injective S hφ_inj).symm
    _ ≤ (((⊤ : SimpleGraph (Fin m)).edgeFinset.powerset : Finset _) : Set _).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((⊤ : SimpleGraph (Fin m)).edgeFinset.powerset).card := Set.ncard_coe_finset _
    _ = 2 ^ (⊤ : SimpleGraph (Fin m)).edgeFinset.card := Finset.card_powerset _
    _ = 2 ^ m.choose 2 := by
          rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma main_proof (i j : ℕ) :
    let R := (i + j).choose i
    (∀ n ≥ R, count i j n = 0) ∧
      (∑' n : ℕ, count i j (n + 1)) ≤
        ∑ n ∈ Finset.range (R - 1), 2 ^ (n + 1).choose 2 := by
  intro R
  refine ⟨fun n hn => count_eq_zero i j n hn, ?_⟩
  have hR_pos : 0 < R := Nat.choose_pos (Nat.le_add_right i j)
  have htsum : (∑' n : ℕ, count i j (n + 1)) = ∑ n ∈ Finset.range (R - 1), count i j (n + 1) := by
    refine tsum_eq_sum fun n hn => ?_
    rw [Finset.mem_range] at hn
    exact count_eq_zero i j (n + 1) (by omega)
  rw [htsum]
  exact Finset.sum_le_sum fun n _ => count_le_pow i j (n + 1)

end OMA.P_mo_72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main :=
  OMA.P_mo_72411.main_proof
