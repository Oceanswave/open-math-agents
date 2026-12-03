import OMAStatements.S_mo_447546
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-447546`.

Take `X = ℝ`, `Y = ℝ`, the middle-thirds Cantor set `C ⊆ [0, 1]`, and `f(x) = infDist x C`.
Both `ℝ` spaces are `T2`, paracompact, and locally weakly contractible (open intervals are
weakly contractible via linear homotopies), and `f` is proper since `C` is compact and
nonempty. Yet `f⁻¹({0}) = C` has uncountably many path components (injecting `ℕ → Bool` into
`ZerothHomotopy C` via middle-third gaps and the intermediate value theorem), whereas for
every open neighborhood `U` of `0`, `f⁻¹(U)` is open in `ℝ` and therefore has only countably
many path components (each containing a rational). Thus `f⁻¹(U)` and `f⁻¹({0})` cannot have
the same weak homotopy type.
-/

namespace OMA.S_mo_447546_Proof

noncomputable section

open Set Topology
open scoped Topology.Homotopy unitInterval

private def cantorTerm (n : ℕ) (s : ℕ → Bool) : ℝ :=
  (if s n then (2 : ℝ) else 0) / 3 ^ (n + 1)

private def cantor (s : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, cantorTerm n s

private def cantorSet : Set ℝ :=
  Set.range cantor

private def distToCantor (x : ℝ) : ℝ :=
  Metric.infDist x cantorSet

private lemma geomBound_eq (n : ℕ) :
    (2 : ℝ) / 3 ^ (n + 1) = (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
  rw [one_div_pow, div_mul_div_comm, mul_one, ← pow_succ']

private lemma summable_geomBound : Summable (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) := by
  have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n :=
    funext geomBound_eq
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 / 3 : ℝ)

private lemma tsum_geomBound : (∑' n : ℕ, (2 : ℝ) / 3 ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) = fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n :=
    funext geomBound_eq
  rw [h, (summable_geometric_of_lt_one (by positivity) (by norm_num)).tsum_mul_left (2 / 3 : ℝ),
    tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma tsum_geomBound_shift (k : ℕ) :
    (∑' i : ℕ, (2 : ℝ) / 3 ^ (i + k + 1)) = 1 / 3 ^ k := by
  have h : (fun i : ℕ => (2 : ℝ) / 3 ^ (i + k + 1)) =
      fun i => (1 / 3 ^ k : ℝ) * ((2 : ℝ) / 3 ^ (i + 1)) := by
    funext i
    rw [div_mul_div_comm, one_mul, show i + k + 1 = k + (i + 1) by omega, pow_add]
  rw [h, summable_geomBound.tsum_mul_left (1 / 3 ^ k : ℝ), tsum_geomBound, mul_one]

private lemma cantorTerm_nonneg (n : ℕ) (s : ℕ → Bool) : 0 ≤ cantorTerm n s := by
  unfold cantorTerm
  cases s n
  · simp
  · simp
    positivity

private lemma cantorTerm_le (n : ℕ) (s : ℕ → Bool) :
    cantorTerm n s ≤ (2 : ℝ) / 3 ^ (n + 1) := by
  unfold cantorTerm
  cases s n
  · simp
    positivity
  · simp

private lemma cantorTerm_summable (s : ℕ → Bool) : Summable (fun n : ℕ => cantorTerm n s) :=
  Summable.of_nonneg_of_le (fun n => cantorTerm_nonneg n s)
    (fun n => cantorTerm_le n s) summable_geomBound

private lemma cantor_continuous : Continuous cantor := by
  refine continuous_tsum (u := fun n : ℕ => (2 : ℝ) / 3 ^ (n + 1)) ?_ summable_geomBound ?_
  · intro n
    have hcont : Continuous (fun b : Bool => (if b then (2 : ℝ) else 0) / 3 ^ (n + 1)) :=
      continuous_of_discreteTopology
    exact hcont.comp (continuous_apply n)
  · intro n s
    rw [Real.norm_eq_abs, abs_of_nonneg (cantorTerm_nonneg n s)]
    exact cantorTerm_le n s

private lemma cantorSet_compact : IsCompact cantorSet :=
  isCompact_range cantor_continuous

private lemma cantorSet_closed : IsClosed cantorSet :=
  cantorSet_compact.isClosed

private lemma cantorSet_nonempty : cantorSet.Nonempty :=
  ⟨cantor (fun _ => false), fun _ => false, rfl⟩

private lemma cantor_nonneg (s : ℕ → Bool) : 0 ≤ cantor s :=
  tsum_nonneg (fun n => cantorTerm_nonneg n s)

private lemma cantor_le_one (s : ℕ → Bool) : cantor s ≤ 1 := by
  calc
    cantor s = ∑' n : ℕ, cantorTerm n s := rfl
    _ ≤ ∑' n : ℕ, (2 : ℝ) / 3 ^ (n + 1) :=
      (cantorTerm_summable s).tsum_le_tsum (fun n => cantorTerm_le n s) summable_geomBound
    _ = 1 := tsum_geomBound

private lemma cantor_split (s : ℕ → Bool) (k : ℕ) :
    cantor s = (∑ j ∈ Finset.range k, cantorTerm j s) + cantorTerm k s +
      ∑' i : ℕ, cantorTerm (i + (k + 1)) s := by
  unfold cantor
  rw [← (cantorTerm_summable s).sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]

private lemma cantor_tail_nonneg (s : ℕ → Bool) (k : ℕ) :
    0 ≤ ∑' i : ℕ, cantorTerm (i + (k + 1)) s :=
  tsum_nonneg (fun i => cantorTerm_nonneg (i + (k + 1)) s)

private lemma cantor_tail_le (s : ℕ → Bool) (k : ℕ) :
    (∑' i : ℕ, cantorTerm (i + (k + 1)) s) ≤ 1 / 3 ^ (k + 1) := by
  have hs : Summable (fun i : ℕ => cantorTerm (i + (k + 1)) s) :=
    (summable_nat_add_iff (f := fun n => cantorTerm n s) (k + 1)).2 (cantorTerm_summable s)
  have hg : Summable (fun i : ℕ => (2 : ℝ) / 3 ^ (i + (k + 1) + 1)) :=
    (summable_nat_add_iff (f := fun n => (2 : ℝ) / 3 ^ (n + 1)) (k + 1)).2 summable_geomBound
  calc
    ∑' i : ℕ, cantorTerm (i + (k + 1)) s
        ≤ ∑' i : ℕ, (2 : ℝ) / 3 ^ (i + (k + 1) + 1) :=
      hs.tsum_le_tsum (fun i => cantorTerm_le (i + (k + 1)) s) hg
    _ = 1 / 3 ^ (k + 1) := tsum_geomBound_shift (k + 1)

private lemma cantor_lt_of_first_diff {u v : ℕ → Bool} {m : ℕ}
    (hprev : ∀ j < m, u j = v j) (hu : u m = false) (hv : v m = true) :
    cantor u < cantor v := by
  have hsum : (∑ j ∈ Finset.range m, cantorTerm j u) =
      ∑ j ∈ Finset.range m, cantorTerm j v := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold cantorTerm
    rw [hprev j (Finset.mem_range.mp hj)]
  have htu : cantorTerm m u = 0 := by simp [cantorTerm, hu]
  have htv : cantorTerm m v = (2 : ℝ) / 3 ^ (m + 1) := by simp [cantorTerm, hv]
  have htail_u : (∑' i : ℕ, cantorTerm (i + (m + 1)) u) ≤ 1 / 3 ^ (m + 1) :=
    cantor_tail_le u m
  have htail_v : 0 ≤ ∑' i : ℕ, cantorTerm (i + (m + 1)) v :=
    cantor_tail_nonneg v m
  have hstep : (1 : ℝ) / 3 ^ (m + 1) < (2 : ℝ) / 3 ^ (m + 1) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  rw [cantor_split u m, cantor_split v m, hsum, htu, htv]
  linarith

private lemma exists_gap_between {s t : ℕ → Bool} {k : ℕ}
    (hprev : ∀ j < k, s j = t j) (hsk : s k = false) (htk : t k = true) :
    ∃ z : ℝ, cantor s < z ∧ z < cantor t ∧ z ∉ cantorSet := by
  classical
  let pref : ℝ := ∑ j ∈ Finset.range k, cantorTerm j s
  let z : ℝ := pref + (3 / 2 : ℝ) / 3 ^ (k + 1)
  have hsz : cantor s < z := by
    have hts : cantorTerm k s = 0 := by simp [cantorTerm, hsk]
    have htail : (∑' i : ℕ, cantorTerm (i + (k + 1)) s) ≤ 1 / 3 ^ (k + 1) := cantor_tail_le s k
    have hsp : cantor s = pref + 0 + ∑' i : ℕ, cantorTerm (i + (k + 1)) s := by
      simpa [pref, hts] using cantor_split s k
    dsimp only [z]
    have hstep : (1 : ℝ) / 3 ^ (k + 1) < (3 / 2 : ℝ) / 3 ^ (k + 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hzt : z < cantor t := by
    have hsum : (∑ j ∈ Finset.range k, cantorTerm j t) = pref := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold cantorTerm
      rw [hprev j (Finset.mem_range.mp hj)]
    have htt : cantorTerm k t = (2 : ℝ) / 3 ^ (k + 1) := by simp [cantorTerm, htk]
    have htail : 0 ≤ ∑' i : ℕ, cantorTerm (i + (k + 1)) t := cantor_tail_nonneg t k
    have hsp : cantor t = pref + (2 : ℝ) / 3 ^ (k + 1) +
        ∑' i : ℕ, cantorTerm (i + (k + 1)) t := by
      simpa [hsum, htt] using cantor_split t k
    dsimp only [z]
    have hstep : (3 / 2 : ℝ) / 3 ^ (k + 1) < (2 : ℝ) / 3 ^ (k + 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  refine ⟨z, hsz, hzt, ?_⟩
  rintro ⟨w, hw⟩
  by_cases hdiff : ∃ j, j < k ∧ w j ≠ s j
  · let m := Nat.find hdiff
    have hm : m < k ∧ w m ≠ s m := Nat.find_spec hdiff
    have hm_prev : ∀ j < m, w j = s j := fun j hj => by
      by_contra hne
      exact Nat.find_min hdiff hj ⟨lt_trans hj hm.1, hne⟩
    cases hwm : w m <;> cases hsm : s m
    · exact hm.2 (hwm.trans hsm.symm)
    · have hws : cantor w < cantor s := cantor_lt_of_first_diff hm_prev hwm hsm
      linarith
    · have htw_prev : ∀ j < m, t j = w j := fun j hj =>
        (hprev j (lt_trans hj hm.1)).symm.trans (hm_prev j hj).symm
      have htm : t m = false := (hprev m hm.1).symm.trans hsm
      have htw : cantor t < cantor w := cantor_lt_of_first_diff htw_prev htm hwm
      linarith
    · exact hm.2 (hwm.trans hsm.symm)
  · have hsame : ∀ j < k, w j = s j := fun j hj => by
      by_contra hne
      exact hdiff ⟨j, hj, hne⟩
    have hsum : (∑ j ∈ Finset.range k, cantorTerm j w) = pref := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold cantorTerm
      rw [hsame j (Finset.mem_range.mp hj)]
    cases hwk : w k
    · have htw : cantorTerm k w = 0 := by simp [cantorTerm, hwk]
      have htail : (∑' i : ℕ, cantorTerm (i + (k + 1)) w) ≤ 1 / 3 ^ (k + 1) := cantor_tail_le w k
      have hsp : cantor w = pref + 0 + ∑' i : ℕ, cantorTerm (i + (k + 1)) w := by
        simpa [hsum, htw] using cantor_split w k
      have hstep : (1 : ℝ) / 3 ^ (k + 1) < (3 / 2 : ℝ) / 3 ^ (k + 1) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      dsimp only [z] at hw
      linarith
    · have htw : cantorTerm k w = (2 : ℝ) / 3 ^ (k + 1) := by simp [cantorTerm, hwk]
      have htail : 0 ≤ ∑' i : ℕ, cantorTerm (i + (k + 1)) w := cantor_tail_nonneg w k
      have hsp : cantor w = pref + (2 : ℝ) / 3 ^ (k + 1) +
          ∑' i : ℕ, cantorTerm (i + (k + 1)) w := by
        simpa [hsum, htw] using cantor_split w k
      have hstep : (3 / 2 : ℝ) / 3 ^ (k + 1) < (2 : ℝ) / 3 ^ (k + 1) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      dsimp only [z] at hw
      linarith

private lemma distToCantor_continuous : Continuous distToCantor :=
  Metric.continuous_infDist_pt cantorSet

private lemma distToCantor_preimage_zero : distToCantor ⁻¹' {0} = cantorSet := by
  ext x
  simp [distToCantor, cantorSet_closed.mem_iff_infDist_zero cantorSet_nonempty]

private lemma distToCantor_proper : IsProperMap distToCantor := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨distToCantor_continuous, fun K hK => ?_⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hsub : distToCantor ⁻¹' K ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro x hx
    have hfx : distToCantor x ≤ |R| := by
      have hmem : distToCantor x ∈ Metric.closedBall (0 : ℝ) R := hKR hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have hnn : 0 ≤ distToCantor x := Metric.infDist_nonneg
      rw [abs_of_nonneg hnn] at hmem
      exact hmem.trans (le_abs_self R)
    have hlb : |x| - 1 ≤ distToCantor x := by
      rw [distToCantor, Metric.le_infDist cantorSet_nonempty]
      rintro c ⟨s, rfl⟩
      rw [Real.dist_eq]
      have hc0 : 0 ≤ cantor s := cantor_nonneg s
      have hc1 : cantor s ≤ 1 := cantor_le_one s
      have htri : |x| ≤ |x - cantor s| + |cantor s| := by
        simpa [sub_add_cancel] using abs_add_le (x - cantor s) (cantor s)
      rw [abs_of_nonneg hc0] at htri
      linarith
    exact abs_le.mp (by linarith)
  exact isCompact_Icc.of_isClosed_subset (hK.isClosed.preimage distToCantor_continuous) hsub

private lemma convex_mem_Ioo {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (t : I) : (1 - (t : ℝ)) * x + (t : ℝ) * y ∈ Set.Ioo a b := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
  constructor
  · have hm : a < min x y := lt_min hx.1 hy.1
    have h1 : (1 - (t : ℝ)) * min x y ≤ (1 - (t : ℝ)) * x :=
      mul_le_mul_of_nonneg_left (min_le_left x y) h1t
    have h2 : (t : ℝ) * min x y ≤ (t : ℝ) * y :=
      mul_le_mul_of_nonneg_left (min_le_right x y) ht0
    linarith
  · have hM : max x y < b := max_lt hx.2 hy.2
    have h1 : (1 - (t : ℝ)) * x ≤ (1 - (t : ℝ)) * max x y :=
      mul_le_mul_of_nonneg_left (le_max_left x y) h1t
    have h2 : (t : ℝ) * y ≤ (t : ℝ) * max x y :=
      mul_le_mul_of_nonneg_left (le_max_right x y) ht0
    linarith

private lemma locallyWeaklyContractible_real : OMA.S_mo_447546.locallyWeaklyContractible ℝ := by
  intro x V hV hxV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  let U : Set ℝ := Set.Ioo (x - r) (x + r)
  have hxU : x ∈ U := ⟨by linarith, by linarith⟩
  have hUV : U ⊆ V := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨U, isOpen_Ioo, hxU, hUV, Relation.EqvGen.rel _ _ ?_⟩
  let g : C(U, Unit) := ContinuousMap.const U ()
  refine ⟨g, ?_, ?_⟩
  · constructor
    · intro p q _
      obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective p
      obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective q
      refine ZerothHomotopy.sound
        { toFun := fun t => ⟨(1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1, convex_mem_Ioo a.2 b.2 t⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)
          source' := by
            ext
            simp
          target' := by
            ext
            simp }
    · intro u
      obtain ⟨⟨⟩, rfl⟩ := ZerothHomotopy.mk_surjective u
      exact ⟨ZerothHomotopy.mk ⟨x, hxU⟩, rfl⟩
  · intro n _ a
    have hconst : ∀ γ : Ω^ (Fin n) U a, GenLoop.Homotopic γ GenLoop.const := by
      intro γ
      refine ⟨{
        toFun := fun p => ⟨(1 - (p.1 : ℝ)) * (γ p.2).1 + (p.1 : ℝ) * a.1,
          convex_mem_Ioo (γ p.2).2 a.2 p.1⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (γ.1.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
        map_zero_left := fun y => by
          ext
          simp
        map_one_left := fun y => by
          ext
          simp [GenLoop.const]
        prop' := fun t y hy => by
          ext
          have hby : (γ y).1 = a.1 := congrArg Subtype.val (GenLoop.boundary γ y hy)
          change (1 - (t : ℝ)) * (γ y).1 + (t : ℝ) * a.1 = (γ y).1
          rw [hby]
          ring }⟩
    constructor
    · intro p q _
      obtain ⟨γ₁, rfl⟩ := Quotient.exists_rep p
      obtain ⟨γ₂, rfl⟩ := Quotient.exists_rep q
      exact Quotient.sound ((hconst γ₁).trans (hconst γ₂).symm)
    · intro q
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
      refine ⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin n) a) GenLoop.const, ?_⟩
      change Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (g a))
          (OMA.S_mo_447546.loopMap g n a GenLoop.const) =
        Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (g a)) γ
      exact congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (g a)))
        (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

private lemma sameWeakType_zerothEquiv {A B : TopCat}
    (h : OMA.S_mo_447546.sameWeakType A B) :
    Nonempty (ZerothHomotopy A ≃ ZerothHomotopy B) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with ⟨f, hbij, _⟩
    exact ⟨Equiv.ofBijective (OMA.S_mo_447546.pathMap f) hbij⟩
  | refl _ => exact ⟨Equiv.refl _⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨e⟩
    exact ⟨e.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁⟩
    rcases ih₂ with ⟨e₂⟩
    exact ⟨e₁.trans e₂⟩

private def cantorZero (s : ℕ → Bool) : (distToCantor ⁻¹' {0} : Set ℝ) :=
  ⟨cantor s, by rw [distToCantor_preimage_zero]; exact ⟨s, rfl⟩⟩

private lemma cantorPi0_injective :
    Function.Injective (fun s : ℕ → Bool => ZerothHomotopy.mk (cantorZero s)) := by
  classical
  intro s t hst
  by_contra hne
  have hdiff : ∃ n : ℕ, s n ≠ t n := by
    by_contra h
    apply hne
    funext n
    by_contra hsn
    exact h ⟨n, hsn⟩
  let k := Nat.find hdiff
  have hk : s k ≠ t k := Nat.find_spec hdiff
  have hprev : ∀ j < k, s j = t j := fun j hj => by
    by_contra hne'
    exact Nat.find_min hdiff hj hne'
  have hst' : Quotient.mk (pathSetoid _) (cantorZero s) =
      Quotient.mk (pathSetoid _) (cantorZero t) := hst
  rcases Quotient.exact hst' with ⟨γ⟩
  have hno_path : ∀ {u v : ℕ → Bool}, (∀ j < k, u j = v j) →
      u k = false → v k = true → Path (cantorZero u) (cantorZero v) → False := by
    intro u v huv hu hv p
    obtain ⟨z, huz, hzv, hzC⟩ := exists_gap_between huv hu hv
    let ψ : ℝ → ℝ := fun r => (p.extend r).1
    have hψ_cont : Continuous ψ := continuous_subtype_val.comp p.continuous_extend
    have hψ0 : ψ 0 = cantor u := congrArg Subtype.val p.extend_zero
    have hψ1 : ψ 1 = cantor v := congrArg Subtype.val p.extend_one
    have hz_mem : z ∈ Set.Icc (ψ 0) (ψ 1) := by
      rw [hψ0, hψ1]
      exact ⟨le_of_lt huz, le_of_lt hzv⟩
    have hIVT := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont.continuousOn hz_mem
    rcases hIVT with ⟨r, _, hr⟩
    have hmem : (p.extend r).1 ∈ cantorSet := by
      rw [← distToCantor_preimage_zero]
      exact (p.extend r).2
    exact hzC (hr ▸ hmem)
  cases hsk : s k <;> cases htk : t k
  · exact hk (hsk.trans htk.symm)
  · exact hno_path hprev hsk htk γ
  · exact hno_path (fun j hj => (hprev j hj).symm) htk hsk γ.symm
  · exact hk (hsk.trans htk.symm)

private lemma zerothHomotopy_open_injective_rat {W : Set ℝ} (hW : IsOpen W) :
    ∃ q : ZerothHomotopy W → ℚ, Function.Injective q := by
  have hex : ∀ c : ZerothHomotopy W, ∃ r : ℚ, ∃ hr : (r : ℝ) ∈ W,
      ZerothHomotopy.mk ⟨(r : ℝ), hr⟩ = c := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x.1 x.2
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x.1 - ε < x.1 + ε by linarith)
    have hIoo_sub : Set.Ioo (x.1 - ε) (x.1 + ε) ⊆ W := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hrIoo : (r : ℝ) ∈ Set.Ioo (x.1 - ε) (x.1 + ε) := ⟨hr1, hr2⟩
    have hxIoo : x.1 ∈ Set.Ioo (x.1 - ε) (x.1 + ε) := ⟨by linarith, by linarith⟩
    refine ⟨r, hIoo_sub hrIoo, ZerothHomotopy.sound
      { toFun := fun t => ⟨(1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * x.1,
          hIoo_sub (convex_mem_Ioo hrIoo hxIoo t)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        source' := by
          ext
          simp
        target' := by
          ext
          simp }⟩
  choose q hqW hq_eq using hex
  refine ⟨q, fun c₁ c₂ hq12 => ?_⟩
  have hsub : (⟨(q c₁ : ℝ), hqW c₁⟩ : W) = ⟨(q c₂ : ℝ), hqW c₂⟩ :=
    Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hq12)
  rw [← hq_eq c₁, ← hq_eq c₂, hsub]

private lemma not_injective_natBool_nat (φ : (ℕ → Bool) → ℕ) (hφ : Function.Injective φ) :
    False := by
  classical
  let d : ℕ → Bool := fun n =>
    if h : ∃ s : ℕ → Bool, φ s = n then !(Classical.choose h n) else false
  have hk : ∃ s : ℕ → Bool, φ s = φ d := ⟨d, rfl⟩
  have hch : Classical.choose hk = d := hφ (Classical.choose_spec hk)
  have hdk : d (φ d) = !(d (φ d)) := by
    calc
      d (φ d) = !(Classical.choose hk (φ d)) := dif_pos hk
      _ = !(d (φ d)) := by rw [hch]
  cases h : d (φ d) <;> simp [h] at hdk

private lemma refutation :
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
        [ParacompactSpace X] [ParacompactSpace Y],
        OMA.S_mo_447546.locallyWeaklyContractible X →
        OMA.S_mo_447546.locallyWeaklyContractible Y →
        ∀ (f : X → Y), IsProperMap f → ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
          ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
            OMA.S_mo_447546.sameWeakType
              (TopCat.of (f ⁻¹' U : Set X)) (TopCat.of (f ⁻¹' {y} : Set X))) := by
  intro hmain
  obtain ⟨U, hU_open, _, _, hweak⟩ :=
    hmain ℝ ℝ locallyWeaklyContractible_real locallyWeaklyContractible_real
      distToCantor distToCantor_proper 0 Set.univ isOpen_univ (Set.mem_univ 0)
  obtain ⟨e⟩ := sameWeakType_zerothEquiv hweak
  obtain ⟨q, hq_inj⟩ := zerothHomotopy_open_injective_rat (hU_open.preimage distToCantor_continuous)
  obtain ⟨eQ, heQ_inj⟩ := Countable.exists_injective_nat ℚ
  exact not_injective_natBool_nat
    (fun s => eQ (q (e.symm (ZerothHomotopy.mk (cantorZero s)))))
    (heQ_inj.comp (hq_inj.comp (e.symm.injective.comp cantorPi0_injective)))

end

end OMA.S_mo_447546_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447546.main) :=
  OMA.S_mo_447546_Proof.refutation
