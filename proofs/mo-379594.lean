import OMAStatements.S_mo_379594
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-379594`: Failure of Hurewicz's Menger-game theorem without finite intersections

We work on the Baire space `X = ℕ → ℕ` with the basic complements of cones
`basic y n k = {x | (∀ i < n, x i = y i) ∧ k ≤ x n}ᶜ` and let `famA` be the family of arbitrary
unions of these basic sets.

1. `famA` is closed under arbitrary unions by definition.
2. Player ONE wins `G_fin(famA, famA)`: after TWO's finite moves `V 0, ..., V (n - 1)`, ONE has
   recursively chosen coordinates `y 0, ..., y (n - 1)` above all indices appearing in TWO's
   previous moves and plays the cover `{basic y n k | k : ℕ}`. The resulting sequence `y` avoids
   every set chosen by TWO.
3. `famA` satisfies `S_fin(famA, famA)`: given covers `U 0, U 1, ...`, we greedily pick one set
   `W n ∈ U (n + 1)` at each step `n` covering the corner point `Function.update y_n len_n k_n` of
   the current uncovered cone `cone y_n len_n k_n`. Either the uncovered set becomes empty, or the
   cone lengths `len_n` diverge so at most one point remains uncovered, which is then covered by a
   single set from `U 0`.
-/

namespace OMA.Mo379594Proof

private def cone (y : ℕ → ℕ) (n k : ℕ) : Set (ℕ → ℕ) :=
  {x | (∀ i < n, x i = y i) ∧ k ≤ x n}

private def basic (y : ℕ → ℕ) (n k : ℕ) : Set (ℕ → ℕ) :=
  (cone y n k)ᶜ

private def famA : Set (Set (ℕ → ℕ)) :=
  {U | ∀ x ∈ U, ∃ y n k, x ∈ basic y n k ∧ basic y n k ⊆ U}

private lemma famA_sUnion : ∀ S : Set (Set (ℕ → ℕ)), S ⊆ famA → ⋃₀ S ∈ famA := by
  intro S hS x ⟨U, hUS, hxU⟩
  obtain ⟨y, n, k, hxb, hbU⟩ := hS hUS x hxU
  exact ⟨y, n, k, hxb, hbU.trans (Set.subset_sUnion_of_mem hUS)⟩

private lemma basic_mem_famA (y : ℕ → ℕ) (n k : ℕ) : basic y n k ∈ famA :=
  fun _ hx => ⟨y, n, k, hx, Set.Subset.rfl⟩

private def basicCover (y : ℕ → ℕ) (n : ℕ) : Set (Set (ℕ → ℕ)) :=
  Set.range (basic y n)

private lemma isCover_basicCover (y : ℕ → ℕ) (n : ℕ) :
    OMA.S_mo_379594.IsCover famA (basicCover y n) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact basic_mem_famA y n k
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    refine ⟨basic y n (x n + 1), ⟨x n + 1, rfl⟩, ?_⟩
    intro hx
    have hle := hx.2
    omega

open Classical in
private noncomputable def nextCoord (y : ℕ → ℕ) (n : ℕ) (V : Set (Set (ℕ → ℕ))) : ℕ :=
  if h : V.Finite then
    h.toFinset.sup (fun U => if hU : ∃ k, U = basic y n k then Classical.choose hU else 0)
  else 0

private lemma not_mem_of_mem_cone_nextCoord {y : ℕ → ℕ} {n : ℕ} {V : Set (Set (ℕ → ℕ))}
    (hVsub : V ⊆ basicCover y n) (hVfin : V.Finite)
    {x : ℕ → ℕ} (hx : x ∈ cone y n (nextCoord y n V)) :
    ∀ U ∈ V, x ∉ U := by
  classical
  intro U hUV
  obtain ⟨k, rfl⟩ := hVsub hUV
  have hU : ∃ k', basic y n k = basic y n k' := ⟨k, rfl⟩
  set f : Set (ℕ → ℕ) → ℕ :=
    fun W => if hW : ∃ k', W = basic y n k' then Classical.choose hW else 0
  have hle : Classical.choose hU ≤ nextCoord y n V := by
    have h1 : f (basic y n k) ≤ hVfin.toFinset.sup f :=
      Finset.le_sup (f := f) (hVfin.mem_toFinset.mpr hUV)
    have h2 : f (basic y n k) = Classical.choose hU := dif_pos hU
    have h3 : nextCoord y n V = hVfin.toFinset.sup f := by
      unfold nextCoord
      exact dif_pos hVfin
    omega
  rw [Classical.choose_spec hU]
  intro hxmem
  exact hxmem ⟨hx.1, le_trans hle hx.2⟩

private noncomputable def stepBranch (st : (ℕ → ℕ) × ℕ) (V : Set (Set (ℕ → ℕ))) :
    (ℕ → ℕ) × ℕ :=
  (Function.update st.1 st.2 (nextCoord st.1 st.2 V), st.2 + 1)

private noncomputable def branch (l : List (Set (Set (ℕ → ℕ)))) : (ℕ → ℕ) × ℕ :=
  l.foldl stepBranch (fun _ => 0, 0)

private lemma oneWins_famA : OMA.S_mo_379594.OneWins famA := by
  refine ⟨fun l => basicCover (branch l).1 (branch l).2,
    fun l => isCover_basicCover (branch l).1 (branch l).2, ?_⟩
  intro V hV
  let seq : ℕ → (ℕ → ℕ) × ℕ := fun n => branch ((List.range n).map V)
  have hseq_succ : ∀ n, seq (n + 1) = stepBranch (seq n) (V n) := by
    intro n
    simp only [seq, branch, List.range_succ, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : ∀ n, (seq n).2 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hseq_succ, stepBranch, ih]
  let y : ℕ → ℕ := fun n => nextCoord (seq n).1 n (V n)
  have hpref : ∀ n i, i < n → (seq n).1 i = y i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [hseq_succ, stepBranch, hlen]
      by_cases hin : i = n
      · subst hin
        simp only [Function.update_self, y]
      · dsimp only
        rw [Function.update_of_ne hin]
        exact ih i (by omega)
  intro hcov
  have hy_mem : y ∈ ⋃₀ (⋃ n, V n) := by
    rw [hcov]
    trivial
  rcases Set.mem_sUnion.mp hy_mem with ⟨U, hU_iUnion, hyU⟩
  rcases Set.mem_iUnion.mp hU_iUnion with ⟨n, hUV⟩
  have hsub : V n ⊆ basicCover (seq n).1 n := by
    have h1 := (hV n).1
    dsimp only at h1
    change V n ⊆ basicCover (seq n).1 (seq n).2 at h1
    rw [hlen n] at h1
    exact h1
  have hy_cone : y ∈ cone (seq n).1 n (nextCoord (seq n).1 n (V n)) := by
    refine ⟨fun i hi => (hpref n i hi).symm, le_rfl⟩
  exact not_mem_of_mem_cone_nextCoord hsub (hV n).2 hy_cone U hUV hyU

private lemma step_cover (y : ℕ → ℕ) (n k : ℕ) {C : Set (Set (ℕ → ℕ))}
    (hC : OMA.S_mo_379594.IsCover famA C) :
    ∃ W ∈ C,
      (cone y n k ⊆ W) ∨
      (∃ l, k < l ∧ cone y n k \ W ⊆ cone y n l) ∨
      (∃ t r l, n < r ∧ cone y n k \ W ⊆ cone t r l) := by
  let x₀ : ℕ → ℕ := Function.update y n k
  have hx₀_cov : x₀ ∈ ⋃₀ C := by
    rw [hC.2]
    trivial
  rcases Set.mem_sUnion.mp hx₀_cov with ⟨W, hWC, hx₀W⟩
  obtain ⟨t, r, l, hx₀b, hbW⟩ := hC.1 hWC x₀ hx₀W
  refine ⟨W, hWC, ?_⟩
  by_cases hempty : (cone y n k ∩ cone t r l).Nonempty
  · rcases hempty with ⟨z, hzy, hzt⟩
    rcases lt_trichotomy r n with hrn | rfl | hnr
    · exfalso
      apply hx₀b
      refine ⟨?_, ?_⟩
      · intro i hi
        have hin : i ≠ n := by omega
        have hi_n : i < n := by omega
        calc x₀ i = y i := Function.update_of_ne hin k y
          _ = z i := (hzy.1 i hi_n).symm
          _ = t i := hzt.1 i hi
      · have hrne : r ≠ n := by omega
        calc l ≤ z r := hzt.2
          _ = y r := hzy.1 r hrn
          _ = x₀ r := (Function.update_of_ne hrne k y).symm
    · right; left
      have hkl : k < l := by
        by_contra hnot
        apply hx₀b
        refine ⟨?_, ?_⟩
        · intro i hi
          have hir : i ≠ r := by omega
          calc x₀ i = y i := Function.update_of_ne hir k y
            _ = z i := (hzy.1 i hi).symm
            _ = t i := hzt.1 i hi
        · simp only [x₀, Function.update_self]
          omega
      refine ⟨l, hkl, ?_⟩
      intro x ⟨hxy, hxW⟩
      have hxt : x ∈ cone t r l := by
        by_contra hnot
        exact hxW (hbW hnot)
      exact ⟨hxy.1, hxt.2⟩
    · right; right
      refine ⟨t, r, l, hnr, ?_⟩
      intro x ⟨_, hxW⟩
      by_contra hnot
      exact hxW (hbW hnot)
  · left
    intro x hxy
    by_contra hxW
    have hxt : x ∈ cone t r l := by
      by_contra hnot
      exact hxW (hbW hnot)
    exact hempty ⟨x, hxy, hxt⟩

private abbrev State := Option ((ℕ → ℕ) × ℕ × ℕ)

private lemma sFin_famA : OMA.S_mo_379594.SFin famA := by
  classical
  intro U hU
  have hstep : ∀ (n : ℕ) (st : State),
      ∃ p : State × Set (ℕ → ℕ),
        (st = none → p.1 = none) ∧
        (∀ y len k, st = some (y, len, k) →
          p.2 ∈ U (n + 1) ∧
          ((p.1 = none ∧ cone y len k ⊆ p.2) ∨
           (∃ l, k < l ∧ p.1 = some (y, len, l) ∧ cone y len k \ p.2 ⊆ cone y len l) ∨
           (∃ t r l, len < r ∧ p.1 = some (t, r, l) ∧ cone y len k \ p.2 ⊆ cone t r l))) := by
    intro n st
    cases st with
    | none =>
      exact ⟨(none, ∅), fun _ => rfl, fun _ _ _ h => by cases h⟩
    | some q =>
      rcases q with ⟨y, len, k⟩
      obtain ⟨W, hWU, hcases⟩ := step_cover y len k (hU (n + 1))
      rcases hcases with hsub | ⟨l, hkl, hsub⟩ | ⟨t, r, l, hlr, hsub⟩
      · refine ⟨(none, W), (fun h => by cases h), ?_⟩
        intro y' len' k' hq
        injection hq with hq'
        rcases Prod.mk.inj hq' with ⟨rfl, hq''⟩
        rcases Prod.mk.inj hq'' with ⟨rfl, rfl⟩
        exact ⟨hWU, Or.inl ⟨rfl, hsub⟩⟩
      · refine ⟨(some (y, len, l), W), (fun h => by cases h), ?_⟩
        intro y' len' k' hq
        injection hq with hq'
        rcases Prod.mk.inj hq' with ⟨rfl, hq''⟩
        rcases Prod.mk.inj hq'' with ⟨rfl, rfl⟩
        exact ⟨hWU, Or.inr (Or.inl ⟨l, hkl, rfl, hsub⟩)⟩
      · refine ⟨(some (t, r, l), W), (fun h => by cases h), ?_⟩
        intro y' len' k' hq
        injection hq with hq'
        rcases Prod.mk.inj hq' with ⟨rfl, hq''⟩
        rcases Prod.mk.inj hq'' with ⟨rfl, rfl⟩
        exact ⟨hWU, Or.inr (Or.inr ⟨t, r, l, hlr, rfl, hsub⟩)⟩
  let nextPair : ℕ → State → State × Set (ℕ → ℕ) :=
    fun n st => Classical.choose (hstep n st)
  have hnextPair : ∀ n st,
      (st = none → (nextPair n st).1 = none) ∧
      (∀ y len k, st = some (y, len, k) →
        (nextPair n st).2 ∈ U (n + 1) ∧
        (((nextPair n st).1 = none ∧ cone y len k ⊆ (nextPair n st).2) ∨
         (∃ l, k < l ∧ (nextPair n st).1 = some (y, len, l) ∧
           cone y len k \ (nextPair n st).2 ⊆ cone y len l) ∨
         (∃ t r l, len < r ∧ (nextPair n st).1 = some (t, r, l) ∧
           cone y len k \ (nextPair n st).2 ⊆ cone t r l))) :=
    fun n st => Classical.choose_spec (hstep n st)
  let st : ℕ → State := Nat.rec (some (fun _ => 0, 0, 0)) (fun n cur => (nextPair n cur).1)
  let W : ℕ → Set (ℕ → ℕ) := fun n => (nextPair n (st n)).2
  have hst_succ : ∀ n, st (n + 1) = (nextPair n (st n)).1 := fun _ => rfl
  let R : Set (ℕ → ℕ) := {x | ∀ n, (st n).isSome → x ∉ W n}
  have hinv : ∀ x ∈ R, ∀ n, ∃ y len k, st n = some (y, len, k) ∧ x ∈ cone y len k := by
    intro x hxR n
    induction n with
    | zero =>
      exact ⟨fun _ => 0, 0, 0, rfl, fun i hi => by omega, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨y, len, k, hstn, hxcone⟩ := ih
      have hxnotW : x ∉ W n := hxR n (by rw [hstn]; rfl)
      have hspec := (hnextPair n (st n)).2 y len k hstn
      rw [hst_succ]
      rcases hspec.2 with ⟨_, hsub⟩ | ⟨l, _, hst', hsub⟩ | ⟨t, r, l, _, hst', hsub⟩
      · exact False.elim (hxnotW (hsub hxcone))
      · exact ⟨y, len, l, hst', hsub ⟨hxcone, hxnotW⟩⟩
      · exact ⟨t, r, l, hst', hsub ⟨hxcone, hxnotW⟩⟩
  have hR_sub : R.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    have hdiv : ∀ m : ℕ, ∃ n y len k, st n = some (y, len, k) ∧ m ≤ len := by
      intro m
      induction m with
      | zero =>
        exact ⟨0, fun _ => 0, 0, 0, rfl, le_rfl⟩
      | succ m ih =>
        obtain ⟨n₀, y₀, len₀, k₀, hst₀, hmlen⟩ := ih
        by_cases hgt : m < len₀
        · exact ⟨n₀, y₀, len₀, k₀, hst₀, hgt⟩
        · have hlen_eq : len₀ = m := by omega
          by_contra hno
          have hstay : ∀ d : ℕ, ∃ k, st (n₀ + d) = some (y₀, len₀, k) ∧ k₀ + d ≤ k := by
            intro d
            induction d with
            | zero => exact ⟨k₀, hst₀, le_rfl⟩
            | succ d ihd =>
              obtain ⟨k, hstd, hkd⟩ := ihd
              have hspec := (hnextPair (n₀ + d) (st (n₀ + d))).2 y₀ len₀ k hstd
              have hne_none : st (n₀ + d + 1) ≠ none := by
                obtain ⟨_, _, _, hsome, _⟩ := hinv x₁ hx₁ (n₀ + d + 1)
                rw [hsome]
                simp
              rw [show n₀ + (d + 1) = n₀ + d + 1 by omega, hst_succ]
              rcases hspec.2 with ⟨hnone, _⟩ | ⟨l, hkl, hst', _⟩ | ⟨t, r, l, hlr, hst', _⟩
              · rw [hst_succ] at hne_none
                exact False.elim (hne_none hnone)
              · exact ⟨l, hst', by omega⟩
              · exfalso
                apply hno
                refine ⟨n₀ + d + 1, t, r, l, ?_, by omega⟩
                rw [hst_succ]
                exact hst'
          obtain ⟨k, hstd, hkd⟩ := hstay (x₁ len₀ + 1)
          obtain ⟨y', len', k', hst', hx₁c⟩ := hinv x₁ hx₁ (n₀ + (x₁ len₀ + 1))
          rw [hstd] at hst'
          injection hst' with hq
          rcases Prod.mk.inj hq with ⟨rfl, hq'⟩
          rcases Prod.mk.inj hq' with ⟨rfl, rfl⟩
          have hle := hx₁c.2
          omega
    funext m
    obtain ⟨n, y, len, k, hstn, hmlen⟩ := hdiv (m + 1)
    obtain ⟨y₁, len₁, k₁, hst₁, hx₁c⟩ := hinv x₁ hx₁ n
    obtain ⟨y₂, len₂, k₂, hst₂, hx₂c⟩ := hinv x₂ hx₂ n
    rw [hstn] at hst₁ hst₂
    injection hst₁ with hq₁
    rcases Prod.mk.inj hq₁ with ⟨rfl, hq₁'⟩
    rcases Prod.mk.inj hq₁' with ⟨rfl, rfl⟩
    injection hst₂ with hq₂
    rcases Prod.mk.inj hq₂ with ⟨rfl, hq₂'⟩
    rcases Prod.mk.inj hq₂' with ⟨rfl, rfl⟩
    calc x₁ m = y m := hx₁c.1 m (by omega)
      _ = x₂ m := (hx₂c.1 m (by omega)).symm
  have hmem0 : ∀ x : ℕ → ℕ, ∃ W ∈ U 0, x ∈ W :=
    fun x => Set.mem_sUnion.mp (by rw [(hU 0).2]; trivial)
  let V0 : Set (Set (ℕ → ℕ)) :=
    if hR : R.Nonempty then {Classical.choose (hmem0 (Classical.choose hR))} else ∅
  let V : ℕ → Set (Set (ℕ → ℕ))
    | 0 => V0
    | n + 1 => if (st n).isSome then {W n} else ∅
  refine ⟨V, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      dsimp only [V, V0]
      split_ifs with hR
      · exact ⟨Set.singleton_subset_iff.mpr (Classical.choose_spec (hmem0 (Classical.choose hR))).1,
          Set.finite_singleton _⟩
      · exact ⟨Set.empty_subset _, Set.finite_empty⟩
    | succ n =>
      dsimp only [V]
      split_ifs with hs
      · cases hstn : st n with
        | none => simp [hstn] at hs
        | some q =>
          rcases q with ⟨y, len, k⟩
          exact ⟨Set.singleton_subset_iff.mpr ((hnextPair n (st n)).2 y len k hstn).1,
            Set.finite_singleton _⟩
      · exact ⟨Set.empty_subset _, Set.finite_empty⟩
  · ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxR : x ∈ R
    · have hR : R.Nonempty := ⟨x, hxR⟩
      have hspec := Classical.choose_spec (hmem0 (Classical.choose hR))
      refine ⟨Classical.choose (hmem0 (Classical.choose hR)), ⟨0, ?_⟩, ?_⟩
      · dsimp only [V, V0]
        rw [dif_pos hR]
        exact Set.mem_singleton _
      · rw [hR_sub hxR (Classical.choose_spec hR)]
        exact hspec.2
    · simp only [R, Set.mem_ofPred_eq] at hxR
      push Not at hxR
      rcases hxR with ⟨n, hs, hxW⟩
      refine ⟨W n, ⟨n + 1, ?_⟩, hxW⟩
      dsimp only [V]
      rw [if_pos hs]
      exact Set.mem_singleton _

end OMA.Mo379594Proof

theorem OMA.solution : type_of% @OMA.S_mo_379594.main :=
  ⟨ℕ → ℕ, OMA.Mo379594Proof.famA, OMA.Mo379594Proof.famA_sUnion,
    OMA.Mo379594Proof.oneWins_famA, OMA.Mo379594Proof.sFin_famA⟩
