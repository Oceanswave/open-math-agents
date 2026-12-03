import OMAReductions.R_mo_104683_R1

/-!
# Recovering an operator from its disjoint coordinate blocks
Credit: @Oceanswave

Average over the cuts of a finite coordinate set. An off-diagonal entry is
selected by one quarter of the cuts, and the diagonal is bounded by the
Hilbert operator norm. The bound 4C+1 survives finite truncation in lᵖ.
-/
noncomputable section
namespace CoordinateCuts
open Finset Filter
open scoped ENNReal Topology

abbrev E (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

def vec (p : ℝ≥0∞) (s : Finset ℕ) (c : ℕ → ℝ) : E p := ∑ i ∈ s, lp.single p i (c i)

/-- Exactly one quarter of all cuts put j in the input and i in the output. -/
lemma cut_count (s : Finset ℕ) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    4 * (s.powerset.filter (fun m => i ∉ m ∧ j ∈ m)).card = s.powerset.card := by
  classical
  let u := (s.erase i).erase j
  have hje : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have eq : s.powerset.filter (fun m => i ∉ m ∧ j ∈ m) = u.powerset.image (insert j) := by
    ext m
    simp only [mem_filter,mem_powerset,mem_image]
    constructor
    · rintro ⟨hm,hi',hj'⟩
      refine ⟨m.erase j,?_,insert_erase hj'⟩
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_erase.mpr
        ⟨fun he => hi' (he ▸ (mem_erase.mp hx).2),hm (mem_erase.mp hx).2⟩⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨insert_subset hj (fun x hx => ?_),?_,mem_insert_self _ _⟩
      · exact mem_of_mem_erase (mem_of_mem_erase (hv hx))
      · simp only [mem_insert,not_or]
        exact ⟨hne,fun h => (notMem_erase i s) (mem_of_mem_erase (hv h))⟩
  have hinj : Set.InjOn (insert j) (u.powerset : Set (Finset ℕ)) := by
    intro x hx y hy he
    have hxj : j ∉ x := fun h => (notMem_erase j (s.erase i)) (mem_powerset.mp hx h)
    have hyj : j ∉ y := fun h => (notMem_erase j (s.erase i)) (mem_powerset.mp hy h)
    simpa [hxj,hyj] using congrArg (fun m : Finset ℕ => m.erase j) he
  rw [eq,card_image_of_injOn hinj,card_powerset,card_powerset]
  have hsz : s.card = u.card + 2 := by
    have a := card_erase_add_one hi
    have b := card_erase_add_one hje
    dsimp [u]; omega
  rw [hsz,pow_add]
  omega

lemma vec_apply (p : ℝ≥0∞) (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    vec p s c i = if i ∈ s then c i else 0 := by
  classical
  simp only [vec,lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  simp

lemma vec_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Finset ℕ) (x : E p) :
    ‖vec p s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro i
  rw [vec_apply]
  split <;> simp

lemma expand (T : E 2 →L[ℝ] E 2) (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    T (vec 2 s c) i = ∑ j ∈ s, c j * T (lp.single 2 j 1) i := by
  simp only [vec,map_sum,lp.coeFn_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  have eq : lp.single 2 j (c j) = c j • (lp.single 2 j (1 : ℝ) : E 2) := by
    simpa using (lp.single_smul (E := fun _ : ℕ => ℝ) 2 j (c j) (1 : ℝ))
  rw [eq,map_smul]
  rfl

def block (p : ℝ≥0∞) (T : E 2 →L[ℝ] E 2) (s m : Finset ℕ) (c : ℕ → ℝ) :=
  vec p (s \ m) (T (vec 2 m c))

lemma block_apply (p : ℝ≥0∞) (T : E 2 →L[ℝ] E 2) (s m : Finset ℕ)
    (hm : m ⊆ s) (c : ℕ → ℝ) {i : ℕ} (hi : i ∈ s) :
    block p T s m c i = ∑ j ∈ s,
      if i ∉ m ∧ j ∈ m then c j * T (lp.single 2 j 1) i else 0 := by
  classical
  by_cases h : i ∈ m
  · simp [block,vec_apply,h]
  · rw [block,vec_apply,if_pos (mem_sdiff.mpr ⟨hi,h⟩),expand]
    simp only [h,not_false_eq_true,true_and,← sum_filter]
    congr 1
    ext j
    simp [and_iff_right_of_imp (fun hj => hm hj)]

lemma cut_sum (s : Finset ℕ) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (v : ℝ) :
    4 * (∑ m ∈ s.powerset, if i ∉ m ∧ j ∈ m then v else 0) =
      if j = i then 0 else (s.powerset.card : ℝ) * v := by
  classical
  by_cases eq : j = i
  · subst j
    simp
  · rw [if_neg eq,← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    congr 1
    exact_mod_cast cut_count s hi hj (Ne.symm eq)

lemma four_cuts (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E 2 →L[ℝ] E 2) (s : Finset ℕ) (c : ℕ → ℝ) :
    (4 : ℝ) • (∑ m ∈ s.powerset, block p T s m c) =
      (s.powerset.card : ℝ) • (vec p s (T (vec 2 s c)) -
        vec p s (fun i => c i * T (lp.single 2 i 1) i)) := by
  classical
  apply lp.ext
  funext i
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_sub,Pi.sub_apply,vec_apply]
  by_cases hi : i ∈ s
  · simp only [hi,if_true,expand]
    calc
      4 * ∑ m ∈ s.powerset, block p T s m c i =
          4 * ∑ j ∈ s, ∑ m ∈ s.powerset, if i ∉ m ∧ j ∈ m
            then c j * T (lp.single 2 j 1) i else 0 := by
              rw [sum_comm]
              congr 1
              exact sum_congr rfl fun m hm => block_apply p T s m (mem_powerset.mp hm) c hi
      _ = ∑ j ∈ s, if j = i then 0 else (s.powerset.card : ℝ) * (c j * T (lp.single 2 j 1) i) := by
            rw [mul_sum]
            exact sum_congr rfl fun j hj => cut_sum s hi hj _
      _ = _ := by
        rw [mul_sub,mul_sum]
        have eq := sum_erase_add (s := s) (fun j => (s.powerset.card : ℝ) * (c j * T (lp.single 2 j 1) i)) hi
        rw [← eq]
        rw [add_sub_cancel_right]
        have flip (j : ℕ) (v : ℝ) : (if j = i then 0 else v) = (if j ≠ i then v else 0) := by
          by_cases h : j = i <;> simp [h]
        simp_rw [flip]
        rw [← sum_filter]
        congr 1
        ext j
        simp [and_comm]
  · simp only [hi,if_false,sub_self,mul_zero]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro m _
    simp [block,vec_apply,hi]

lemma diagonal_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : E 2 →L[ℝ] E 2) (hT : ‖T‖ ≤ 1)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖vec p s (fun i => c i * T (lp.single 2 i 1) i)‖ ≤ ‖vec p s c‖ := by
  apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro i
  rw [vec_apply,vec_apply]
  split
  · rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    calc
      ‖T (lp.single 2 i 1) i‖ ≤ ‖T (lp.single 2 i 1)‖ := lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖T‖ * ‖(lp.single 2 i 1 : E 2)‖ := T.le_opNorm _
      _ ≤ 1 := by simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using hT
  · rfl

lemma square_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : E 2 →L[ℝ] E 2) (hT : ‖T‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (test : ∀ (s t : Finset ℕ), Disjoint s t → ∀ c : ℕ → ℝ,
      ‖vec p t (T (vec 2 s c))‖ ≤ C * ‖vec p s c‖)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖vec p s (T (vec 2 s c))‖ ≤ (4*C + 1) * ‖vec p s c‖ := by
  classical
  let out := vec p s (T (vec 2 s c))
  let diag := vec p s (fun i => c i * T (lp.single 2 i 1) i)
  have each (m) (hm : m ∈ s.powerset) : ‖block p T s m c‖ ≤ C * ‖vec p s c‖ := by
    refine (test m (s \ m) Finset.disjoint_sdiff c).trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    intro i
    by_cases hi : i ∈ m
    · simp [vec_apply,hi,mem_powerset.mp hm hi]
    · simp [vec_apply,hi]
  have total : ‖∑ m ∈ s.powerset, block p T s m c‖ ≤ (s.powerset.card : ℝ) * (C * ‖vec p s c‖) :=
    (norm_sum_le _ _).trans (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum each)
  have eq := congrArg norm (four_cuts p T s c)
  change ‖(4 : ℝ) • _‖ = ‖(s.powerset.card : ℝ) • (out-diag)‖ at eq
  simp only [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at eq
  have pos : (0 : ℝ) < s.powerset.card := by simp
  have diff : ‖out-diag‖ ≤ 4 * (C * ‖vec p s c‖) := by
    apply (le_of_mul_le_mul_left _ pos)
    rw [← eq]
    linarith only [total]
  have triangle := norm_add_le (out-diag) diag
  rw [sub_add_cancel] at triangle
  change ‖out‖ ≤ _
  have hd : ‖diag‖ ≤ ‖vec p s c‖ := diagonal_bound T hT s c
  linarith only [diff,triangle,hd]

set_option maxHeartbeats 1200000 in
lemma vec_dist {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Finset ℕ) (x y : E p) :
    dist (vec p s x) (vec p s y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have eq : vec p s x - vec p s y = vec p s (x-y) := by
    apply lp.ext
    funext i
    change vec p s x i - vec p s y i = vec p s (x-y) i
    by_cases h : i ∈ s <;> simp [vec_apply,h]
  rw [eq]
  exact vec_norm_le (p := p) s (x-y)

lemma truncated_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : Finset ℕ → E p) (y : E p) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun s => vec p s (x s)) atTop (𝓝 y) := by
  have hy : Tendsto (fun s => vec p s y) atTop (𝓝 y) := lp.hasSum_single hp y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε)] with s hs ht
  have triangle := dist_triangle (vec p s (x s)) (vec p s y) y
  have cmp := vec_dist s (x s) y
  linarith

theorem full_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hfin : p ≠ ⊤)
    (T : E 2 →L[ℝ] E 2) (hT : ‖T‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (test : ∀ (s t : Finset ℕ), Disjoint s t → ∀ c : ℕ → ℝ,
      ‖vec p t (T (vec 2 s c))‖ ≤ C * ‖vec p s c‖)
    (hc : Continuous (lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp)) (x : E 2) :
    ‖lp.linearMapOfLE ℝ _ hp (T x)‖ ≤ (4*C+1) * ‖lp.linearMapOfLE ℝ _ hp x‖ := by
  let e := lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp
  have hx : Tendsto (fun s => vec 2 s x) atTop (𝓝 x) := lp.hasSum_single (by norm_num) x
  have hF : Tendsto (fun s => e (T (vec 2 s x))) atTop (𝓝 (e (T x))) :=
    (hc.tendsto _).comp ((T.continuous.tendsto _).comp hx)
  have hL := (truncated_limit hfin _ _ hF).norm
  have hR : Tendsto (fun s => vec p s (e x)) atTop (𝓝 (e x)) := lp.hasSum_single hfin (e x)
  apply le_of_tendsto_of_tendsto' hL (tendsto_const_nhds.mul hR.norm)
  intro s
  exact square_bound T hT hC test s x

end CoordinateCuts

theorem OMA.solution : OMA.R_mo_104683_R1.H2 := by
  intro p h1 hp hfin T hT
  dsimp only
  rintro ⟨C,hC,test⟩
  exact ⟨4*C+1,CoordinateCuts.full_bound hp hfin T hT hC test
    (OMA.R_mo_104683_R1.continuous_inclusion hp)⟩
