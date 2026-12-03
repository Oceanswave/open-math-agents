import OMAReductions.R_mo_10885_R1
import Mathlib

open OMA.S_mo_10885 OMA.R_mo_10885_R1 Set MeasureTheory Finset
open scoped Pointwise ENNReal Topology

/-- Rounding all edge lengths upward preserves even degenerate triangles. -/
private theorem round_metric {n : ℕ} {x : Edge n → ℝ} (hx : x ∈ metricCone n) :
    triangle (fun e => ⌈x e⌉₊) := by
  have commute (i j : Fin n) : entry (fun e => ⌈x e⌉₊) i j = ⌈entry x i j⌉₊ := by
    unfold entry
    split <;> first | rfl | split <;> simp
  intro i j k
  simp only [commute]
  exact (Nat.ceil_mono (hx.2 i j k)).trans (Nat.ceil_add_le _ _)

/-- Independently perturb every integer off-diagonal length upward by
between one and two. The unit lower margins on two legs absorb the entire
two-unit upper error on the third. -/
private theorem boxes_inside {n : ℕ} {w : Edge n → ℕ} {x : Edge n → ℝ}
    (hw : triangle w) (hx : ∀ e, (w e : ℝ)+1 ≤ x e ∧ x e ≤ (w e : ℝ)+2) :
    x ∈ metricCone n := by
  have bounds (i j : Fin n) (h : i ≠ j) :
      ((entry w i j : ℕ) : ℝ)+1 ≤ entry x i j ∧ entry x i j ≤ ((entry w i j : ℕ) : ℝ)+2 := by
    rcases lt_or_gt_of_ne h with h | h
    · simpa [entry,h] using hx ⟨(i,j),h⟩
    · simpa [entry,h,h.not_gt] using hx ⟨(j,i),h⟩
  have nn (i j : Fin n) : 0 ≤ entry x i j := by
    by_cases h : i = j
    · simp [entry,h]
    · linarith [(bounds i j h).1, Nat.cast_nonneg (α := ℝ) (entry w i j)]
  constructor
  · intro e; linarith [(hx e).1, Nat.cast_nonneg (α := ℝ) (w e)]
  · intro i j k
    by_cases e : i = j
    · subst j; simpa [entry] using add_nonneg (nn i k) (nn k i)
    by_cases f : i = k
    · subst k; simp [entry]
    by_cases g : k = j
    · subst k; simp [entry]
    have tri : ((entry w i j : ℕ) : ℝ) ≤ ((entry w i k : ℕ) : ℝ) + ((entry w k j : ℕ) : ℝ) := by
      exact_mod_cast hw i j k
    linarith [(bounds i j e).2,(bounds i k f).1,(bounds k j g).1]
private theorem scaled {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Edge n → ℝ) :
    r • x ∈ metricCone n ↔ x ∈ metricCone n := by
  have val (i j : Fin n) : entry (r • x) i j = r * entry x i j := by
    unfold entry; split <;> first | rfl | split <;> simp
  change ((∀ e, 0 ≤ r*x e) ∧ ∀ i j k, _) ↔ (∀ e, 0 ≤ x e) ∧ ∀ i j k, _
  simp only [val, ← mul_add, mul_le_mul_iff_right₀ hr, mul_nonneg_iff_of_pos_left hr]

private theorem slice_scale (n : ℕ) {s : ℝ} (hs : 0 < s) :
    {x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < s} = s • {x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < 1} := by
  ext x
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨s⁻¹ • x, ⟨(scaled (inv_pos.mpr hs) x).mpr hx, ?_⟩, smul_inv_smul₀ hs.ne' x⟩
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_lt_iff₀ hs, mul_one] using ht
  · rintro ⟨y, ⟨hy, ht⟩, rfl⟩
    refine ⟨(scaled hs y).mpr hy, ?_⟩
    change ∑ e, s*y e < s
    rw [← Finset.mul_sum]
    simpa using mul_lt_mul_of_pos_left ht hs


private def truncation (n : ℕ) (s : ℝ) : Set (Edge n → ℝ) :=
  {x | x ∈ metricCone n ∧ ∑ e, x e < s}

private noncomputable def grid (n N : ℕ) : Finset (Edge n → Fin (N+1)) := by
  classical
  exact univ.filter fun w => (∑ e, (w e).val) ≤ N ∧ triangle (fun e => (w e).val)

private theorem grid_card (n N : ℕ) : (grid n N).card = latticeCount n N := by
  classical
  unfold latticeCount grid
  congr 1
  ext w; simp

private def cell {n N : ℕ} (c : ℝ) (w : Edge n → Fin (N+1)) : Set (Edge n → ℝ) :=
  Set.univ.pi fun e => Ioc ((w e).val + c) ((w e).val + c + 1)

private theorem volume_cells (n N : ℕ) (c : ℝ) :
    volume (⋃ w ∈ grid n N, cell c w) = (latticeCount n N : ℝ≥0∞) := by
  classical
  have disj : (↑(grid n N) : Set (Edge n → Fin (N+1))).PairwiseDisjoint (cell c) := by
    intro w _ v _ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hne
    funext e
    have hw := hx e (Set.mem_univ e)
    have hv := hy e (Set.mem_univ e)
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with h | h
    · have step : ((w e).val:ℝ) + 1 ≤ (v e).val := by exact_mod_cast h
      linarith [hw.2, hv.1]
    · have step : ((v e).val:ℝ) + 1 ≤ (w e).val := by exact_mod_cast h
      linarith [hv.2, hw.1]
  rw [measure_biUnion_finset disj (fun _ _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  simp [cell, volume_pi_pi, Real.volume_Ioc, grid_card]

private theorem lower_cover (n N : ℕ) :
    truncation n ((N:ℝ)-edges n) ⊆ ⋃ w ∈ grid n N, cell (-1) w := by
  classical
  rintro x ⟨hx,hs⟩
  let a (e : Edge n) := ⌈x e⌉₊
  have total : (∑ e, a e) ≤ N := by
    have add : (∑ e, (a e:ℝ)) ≤ ∑ e, (x e + 1) :=
      sum_le_sum fun e _ => (Nat.ceil_lt_add_one (hx.1 e)).le
    rw [sum_add_distrib] at add
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at add
    have : (∑ e, (a e:ℝ)) ≤ (N:ℝ) := by dsimp [edges] at hs; linarith
    exact_mod_cast this
  let w (e : Edge n) : Fin (N+1) :=
    ⟨a e, Nat.lt_succ_of_le ((single_le_sum (fun i _ => Nat.zero_le (a i)) (mem_univ e)).trans total)⟩
  refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · simpa [grid] using And.intro total (round_metric hx)
  · intro e _
    change (a e : ℝ) + -1 < x e ∧ x e ≤ (a e:ℝ) + -1 + 1
    constructor <;> linarith [Nat.ceil_lt_add_one (hx.1 e), Nat.le_ceil (x e), show a e = ⌈x e⌉₊ from rfl]

private theorem upper_cover (n N : ℕ) :
    (⋃ w ∈ grid n N, cell 1 w) ⊆ truncation n ((N:ℝ) + 2 * edges n + 1) := by
  classical
  intro x hx
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hmem,hx⟩ := Set.mem_iUnion.mp hw
  obtain ⟨hs,ht⟩ := (Finset.mem_filter.mp hmem).2
  have box (e : Edge n) : ((w e).val:ℝ)+1 ≤ x e ∧ x e ≤ (w e).val+2 := by
    have b := hx e (Set.mem_univ e)
    exact ⟨b.1.le, by linarith [b.2]⟩
  refine ⟨boxes_inside ht box, ?_⟩
  have bound := sum_le_sum (s := univ) (fun e _ => (box e).2)
  have total : (∑ e, ((w e).val:ℝ)) ≤ (N:ℝ) := by exact_mod_cast hs
  rw [sum_add_distrib] at bound
  simp only [sum_const, card_univ, nsmul_eq_mul] at bound
  dsimp [edges]
  linarith

private theorem unit_finite (n : ℕ) : volume (truncation n 1) ≠ ⊤ := by
  have sub : truncation n 1 ⊆ Icc (0 : Edge n → ℝ) (fun _ => 1) := by
    intro x hx
    refine ⟨hx.1.1, fun e => ?_⟩
    exact ((single_le_sum (fun i _ => hx.1.1 i) (mem_univ e)).trans hx.2.le)
  exact ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne

private theorem slice_volume (n : ℕ) {s : ℝ} (hs : 0 < s) :
    volume (truncation n s) = ENNReal.ofReal (s ^ edges n) * volume (truncation n 1) := by
  unfold truncation
  rw [slice_scale n hs, Measure.addHaar_smul_of_nonneg _ hs.le]
  simp [edges]

private theorem bounds (n N : ℕ) (large : (edges n : ℝ) < N) :
    ((N:ℝ)-edges n)^edges n * (volume (truncation n 1)).toReal ≤ latticeCount n N ∧
    (latticeCount n N : ℝ) ≤ ((N:ℝ)+2*edges n+1)^edges n * (volume (truncation n 1)).toReal := by
  have lo := measure_mono (μ := volume) (lower_cover n N)
  have hi := measure_mono (μ := volume) (upper_cover n N)
  rw [volume_cells, slice_volume n (sub_pos.mpr large)] at lo
  have pos : 0 < (N:ℝ)+2*edges n+1 := by positivity
  rw [volume_cells, slice_volume n pos] at hi
  have h₁ := ENNReal.toReal_mono (by simp) lo
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unit_finite n)) hi
  constructor
  · simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr large.le) _)] using h₁
  · simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg pos.le _)] using h₂

open Filter

theorem OMA.solution : OMA.R_mo_10885_R1.H2 := by
  intro n
  let m := edges n
  let D : ℝ := dilation n
  let V := (volume (truncation n 1)).toReal
  have limits (c : ℝ) : Tendsto (fun j : ℕ => (D + c / (j:ℝ)) ^ m * V) atTop (𝓝 (D^m * V)) := by
    simpa using ((tendsto_const_nhds (x := D)).add (tendsto_const_div_atTop_nhds_zero_nat c)).pow m |>.mul_const V
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (limits (-(m:ℝ))) (limits (2*m+1))
  all_goals
    filter_upwards [eventually_gt_atTop m] with j hj
    have hd : 0 < dilation n := Nat.factorial_pos _
    have hjd : m < j * dilation n := lt_of_lt_of_le hj (Nat.le_mul_of_pos_right j hd)
    have hjp : (0:ℝ) < j := by exact_mod_cast (Nat.zero_le m).trans_lt hj
    obtain ⟨hlo,hhi⟩ := bounds n (j*dilation n) (by exact_mod_cast hjd)
    simp only [Nat.cast_mul] at hlo hhi
  · apply (le_div_iff₀ (pow_pos hjp m)).mpr
    have h : (D + -(m:ℝ) / j) * j = (j:ℝ)*D-m := by field_simp; ring
    calc
      _ = ((j:ℝ)*D-m)^m * V := by rw [← h, mul_pow]; ring
      _ ≤ _ := hlo
  · apply (div_le_iff₀ (pow_pos hjp m)).mpr
    have h : (D + (2*(m:ℝ)+1) / j) * j = (j:ℝ)*D+2*m+1 := by field_simp; ring
    calc
      _ ≤ ((j:ℝ)*D+2*m+1)^m * V := hhi
      _ = _ := by rw [← h, mul_pow]; ring
