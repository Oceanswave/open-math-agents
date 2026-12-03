import OMAStatements.S_arxiv_2610_05838
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2610.05838`: Pairwise touching axis-parallel segments share a unique point

Key steps:
1. Any two segments whose open segments are disjoint intersect in at most one point, because the
   midpoint of two distinct points on a segment lies in its open segment.
2. Two interiorly-disjoint vertical segments meeting at `p` lie on the vertical line `x = p.1` and
   cannot both extend strictly above `p.2` or both strictly below `p.2`; consequently `p` lies
   between any point of the first and any point of the second, and `p` is an endpoint of both.
3. For three pairwise intersecting, interiorly-disjoint axis-parallel segments, at least two share
   an orientation (without loss of generality vertical, using coordinate swap `Prod.swap` for the
   horizontal case). The third segment meets both on `x = p.1`, forcing the common intersection `p`
   either by horizontal constancy or by convexity along `x = p.1`.
4. For four segments, applying the triangle result to `{0, 1, 2}` and `{0, 1, 3}` gives a unique
   common point `p`. At most two segments of the same orientation can pass through `p`, so each
   segment shares its orientation with another segment through `p`, forcing `p` to be an endpoint.
-/

namespace OMA.Sub6B56_Arxiv261005838

private lemma midpoint_mem_openSegment {a b p q : ℝ × ℝ}
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) (hpq : p ≠ q) :
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ openSegment ℝ a b := by
  rcases hp with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
  rcases hq with ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩
  refine ⟨(s₁ + s₂) / 2, (t₁ + t₂) / 2, ?_, ?_, by linarith, ?_⟩
  · by_contra h
    have hs10 : s₁ = 0 := by linarith
    have hs20 : s₂ = 0 := by linarith
    have ht11 : t₁ = 1 := by linarith
    have ht21 : t₂ = 1 := by linarith
    exact hpq (by rw [hs10, hs20, ht11, ht21])
  · by_contra h
    have ht10 : t₁ = 0 := by linarith
    have ht20 : t₂ = 0 := by linarith
    have hs11 : s₁ = 1 := by linarith
    have hs21 : s₂ = 1 := by linarith
    exact hpq (by rw [hs11, hs21, ht10, ht20])
  · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      ring

private lemma inter_subsingleton {a₁ b₁ a₂ b₂ p q : ℝ × ℝ}
    (hdisj : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₂ b₂))
    (hp₁ : p ∈ segment ℝ a₁ b₁) (hp₂ : p ∈ segment ℝ a₂ b₂)
    (hq₁ : q ∈ segment ℝ a₁ b₁) (hq₂ : q ∈ segment ℝ a₂ b₂) :
    p = q := by
  by_contra hpq
  exact Set.disjoint_left.mp hdisj
    (midpoint_mem_openSegment hp₁ hq₁ hpq)
    (midpoint_mem_openSegment hp₂ hq₂ hpq)

private lemma eq_of_swap_eq {p q : ℝ × ℝ} (h : p.swap = q.swap) : p = q :=
  Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)

private lemma mem_segment_swap {a b p : ℝ × ℝ} :
    p.swap ∈ segment ℝ a.swap b.swap ↔ p ∈ segment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, eq_of_swap_eq ?_⟩
    rw [Prod.swap_add, Prod.smul_swap, Prod.smul_swap]
    exact h
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by rw [Prod.swap_add, Prod.smul_swap, Prod.smul_swap]⟩

private lemma mem_openSegment_swap {a b p : ℝ × ℝ} :
    p.swap ∈ openSegment ℝ a.swap b.swap ↔ p ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, eq_of_swap_eq ?_⟩
    rw [Prod.swap_add, Prod.smul_swap, Prod.smul_swap]
    exact h
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by rw [Prod.swap_add, Prod.smul_swap, Prod.smul_swap]⟩

private lemma disjoint_openSegment_swap {a₁ b₁ a₂ b₂ : ℝ × ℝ}
    (h : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₂ b₂)) :
    Disjoint (openSegment ℝ a₁.swap b₁.swap) (openSegment ℝ a₂.swap b₂.swap) := by
  rw [Set.disjoint_left] at h ⊢
  intro p hp₁ hp₂
  have hp₁' : p.swap ∈ openSegment ℝ a₁ b₁ := by
    rw [← mem_openSegment_swap, Prod.swap_swap]
    exact hp₁
  have hp₂' : p.swap ∈ openSegment ℝ a₂ b₂ := by
    rw [← mem_openSegment_swap, Prod.swap_swap]
    exact hp₂
  exact h hp₁' hp₂'

private lemma fst_eq_of_mem_segment_vert {a b p : ℝ × ℝ} (hab : a.1 = b.1)
    (hp : p ∈ segment ℝ a b) : p.1 = a.1 := by
  rcases hp with ⟨s, t, _, _, hst, rfl⟩
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, ← hab, ← add_mul, hst, one_mul]

private lemma snd_eq_of_mem_segment_horiz {a b p : ℝ × ℝ} (hab : a.2 = b.2)
    (hp : p ∈ segment ℝ a b) : p.2 = a.2 := by
  rcases hp with ⟨s, t, _, _, hst, rfl⟩
  rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, ← hab, ← add_mul, hst, one_mul]

private lemma mem_segment_of_fst_eq_of_le {p q r : ℝ × ℝ}
    (hpq : p.1 = q.1) (hrp : r.1 = p.1) (h1 : p.2 ≤ r.2) (h2 : r.2 ≤ q.2) :
    r ∈ segment ℝ p q := by
  by_cases hpeq : p.2 = q.2
  · have hr : r = p := Prod.ext hrp (by linarith)
    rw [hr]
    exact left_mem_segment ℝ p q
  · have hpos : 0 < q.2 - p.2 := by
      have hlt : p.2 < q.2 := lt_of_le_of_ne (le_trans h1 h2) hpeq
      linarith
    refine ⟨1 - (r.2 - p.2) / (q.2 - p.2), (r.2 - p.2) / (q.2 - p.2), ?_, ?_, by ring, ?_⟩
    · have hle : (r.2 - p.2) / (q.2 - p.2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    · exact div_nonneg (by linarith) (le_of_lt hpos)
    · ext
      · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, ← hpq, hrp]
        ring
      · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
        have hne : q.2 - p.2 ≠ 0 := ne_of_gt hpos
        have hrew : (1 - (r.2 - p.2) / (q.2 - p.2)) * p.2 + (r.2 - p.2) / (q.2 - p.2) * q.2 =
            p.2 + (r.2 - p.2) / (q.2 - p.2) * (q.2 - p.2) := by ring
        rw [hrew, div_mul_cancel₀ _ hne]
        ring

private lemma mem_segment_of_fst_eq_of_between {p q r : ℝ × ℝ}
    (hpq : p.1 = q.1) (hrp : r.1 = p.1)
    (h : (p.2 ≤ r.2 ∧ r.2 ≤ q.2) ∨ (q.2 ≤ r.2 ∧ r.2 ≤ p.2)) :
    r ∈ segment ℝ p q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_segment_of_fst_eq_of_le hpq hrp h1 h2
  · rw [segment_symm]
    exact mem_segment_of_fst_eq_of_le hpq.symm (hrp.trans hpq) h1 h2

private lemma vert_not_both_above {a₁ b₁ a₂ b₂ p q₁ q₂ : ℝ × ℝ}
    (hv₁ : a₁.1 = b₁.1) (hv₂ : a₂.1 = b₂.1)
    (hdisj : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₂ b₂))
    (hp₁ : p ∈ segment ℝ a₁ b₁) (hp₂ : p ∈ segment ℝ a₂ b₂)
    (hq₁ : q₁ ∈ segment ℝ a₁ b₁) (hq₂ : q₂ ∈ segment ℝ a₂ b₂) :
    ¬ (p.2 < q₁.2 ∧ p.2 < q₂.2) := by
  rintro ⟨h1, h2⟩
  set r : ℝ × ℝ := (p.1, min q₁.2 q₂.2)
  have hp1x : p.1 = a₁.1 := fst_eq_of_mem_segment_vert hv₁ hp₁
  have hq1x : q₁.1 = a₁.1 := fst_eq_of_mem_segment_vert hv₁ hq₁
  have hp2x : p.1 = a₂.1 := fst_eq_of_mem_segment_vert hv₂ hp₂
  have hq2x : q₂.1 = a₂.1 := fst_eq_of_mem_segment_vert hv₂ hq₂
  have hr1 : r ∈ segment ℝ a₁ b₁ :=
    (convex_segment a₁ b₁).segment_subset hp₁ hq₁
      (mem_segment_of_fst_eq_of_le (hp1x.trans hq1x.symm) rfl
        (le_of_lt (lt_min h1 h2)) (min_le_left _ _))
  have hr2 : r ∈ segment ℝ a₂ b₂ :=
    (convex_segment a₂ b₂).segment_subset hp₂ hq₂
      (mem_segment_of_fst_eq_of_le (hp2x.trans hq2x.symm) rfl
        (le_of_lt (lt_min h1 h2)) (min_le_right _ _))
  have hrp : r = p := inter_subsingleton hdisj hr1 hr2 hp₁ hp₂
  have hreq : r.2 = p.2 := congr_arg Prod.snd hrp
  have hlt : p.2 < r.2 := lt_min h1 h2
  linarith

private lemma vert_not_both_below {a₁ b₁ a₂ b₂ p q₁ q₂ : ℝ × ℝ}
    (hv₁ : a₁.1 = b₁.1) (hv₂ : a₂.1 = b₂.1)
    (hdisj : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₂ b₂))
    (hp₁ : p ∈ segment ℝ a₁ b₁) (hp₂ : p ∈ segment ℝ a₂ b₂)
    (hq₁ : q₁ ∈ segment ℝ a₁ b₁) (hq₂ : q₂ ∈ segment ℝ a₂ b₂) :
    ¬ (q₁.2 < p.2 ∧ q₂.2 < p.2) := by
  rintro ⟨h1, h2⟩
  set r : ℝ × ℝ := (p.1, max q₁.2 q₂.2)
  have hp1x : p.1 = a₁.1 := fst_eq_of_mem_segment_vert hv₁ hp₁
  have hq1x : q₁.1 = a₁.1 := fst_eq_of_mem_segment_vert hv₁ hq₁
  have hp2x : p.1 = a₂.1 := fst_eq_of_mem_segment_vert hv₂ hp₂
  have hq2x : q₂.1 = a₂.1 := fst_eq_of_mem_segment_vert hv₂ hq₂
  have hr1 : r ∈ segment ℝ a₁ b₁ :=
    (convex_segment a₁ b₁).segment_subset hq₁ hp₁
      (mem_segment_of_fst_eq_of_le (hq1x.trans hp1x.symm) (hp1x.trans hq1x.symm)
        (le_max_left _ _) (le_of_lt (max_lt h1 h2)))
  have hr2 : r ∈ segment ℝ a₂ b₂ :=
    (convex_segment a₂ b₂).segment_subset hq₂ hp₂
      (mem_segment_of_fst_eq_of_le (hq2x.trans hp2x.symm) (hp2x.trans hq2x.symm)
        (le_max_right _ _) (le_of_lt (max_lt h1 h2)))
  have hrp : r = p := inter_subsingleton hdisj hr1 hr2 hp₁ hp₂
  have hreq : r.2 = p.2 := congr_arg Prod.snd hrp
  have hlt : r.2 < p.2 := max_lt h1 h2
  linarith

private lemma exists_vert_snd_ne {a b p : ℝ × ℝ} (hne : a ≠ b) (hv : a.1 = b.1)
    (hp : p ∈ segment ℝ a b) : ∃ q ∈ segment ℝ a b, q.2 ≠ p.2 := by
  have hp1 : p.1 = a.1 := fst_eq_of_mem_segment_vert hv hp
  by_cases ha : a = p
  · refine ⟨b, right_mem_segment ℝ a b, fun h2 => hne ?_⟩
    have hb : b = p := Prod.ext (hv.symm.trans hp1.symm) h2
    exact ha.trans hb.symm
  · refine ⟨a, left_mem_segment ℝ a b, fun h2 => ha ?_⟩
    exact Prod.ext hp1.symm h2

private lemma vert_inter_is_endpoint {a₁ b₁ a₂ b₂ p : ℝ × ℝ}
    (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂) (hv₁ : a₁.1 = b₁.1) (hv₂ : a₂.1 = b₂.1)
    (hdisj : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₂ b₂))
    (hp₁ : p ∈ segment ℝ a₁ b₁) (hp₂ : p ∈ segment ℝ a₂ b₂) :
    p = a₁ ∨ p = b₁ := by
  by_contra h
  push Not at h
  rcases h with ⟨hpa, hpb⟩
  have hopen : p ∈ openSegment ℝ a₁ b₁ := mem_openSegment_of_ne_left_right hpa.symm hpb.symm hp₁
  rcases hopen with ⟨s, t, hs, ht, hst, hp_eq⟩
  have hp2_eq : p.2 = s * a₁.2 + t * b₁.2 := by
    have h2 := congr_arg Prod.snd hp_eq
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul] at h2
    exact h2.symm
  have hab2 : a₁.2 ≠ b₁.2 := fun h2 => hne₁ (Prod.ext hv₁ h2)
  obtain ⟨q₂, hq₂, hq₂ne⟩ := exists_vert_snd_ne hne₂ hv₂ hp₂
  rcases lt_or_gt_of_ne hq₂ne with hq_lt | hq_gt
  · rcases lt_or_gt_of_ne hab2 with hab_lt | hab_gt
    · exact vert_not_both_below hv₁ hv₂ hdisj hp₁ hp₂ (left_mem_segment ℝ a₁ b₁) hq₂
        ⟨by
          have : 0 < t * (b₁.2 - a₁.2) := mul_pos ht (sub_pos.mpr hab_lt)
          linarith [show p.2 - a₁.2 = t * (b₁.2 - a₁.2) by rw [hp2_eq]; linear_combination a₁.2 * hst],
         hq_lt⟩
    · exact vert_not_both_below hv₁ hv₂ hdisj hp₁ hp₂ (right_mem_segment ℝ a₁ b₁) hq₂
        ⟨by
          have : 0 < s * (a₁.2 - b₁.2) := mul_pos hs (sub_pos.mpr hab_gt)
          linarith [show p.2 - b₁.2 = s * (a₁.2 - b₁.2) by rw [hp2_eq]; linear_combination b₁.2 * hst],
         hq_lt⟩
  · rcases lt_or_gt_of_ne hab2 with hab_lt | hab_gt
    · exact vert_not_both_above hv₁ hv₂ hdisj hp₁ hp₂ (right_mem_segment ℝ a₁ b₁) hq₂
        ⟨by
          have : 0 < s * (b₁.2 - a₁.2) := mul_pos hs (sub_pos.mpr hab_lt)
          linarith [show b₁.2 - p.2 = s * (b₁.2 - a₁.2) by rw [hp2_eq]; linear_combination -b₁.2 * hst],
         hq_gt⟩
    · exact vert_not_both_above hv₁ hv₂ hdisj hp₁ hp₂ (left_mem_segment ℝ a₁ b₁) hq₂
        ⟨by
          have : 0 < t * (a₁.2 - b₁.2) := mul_pos ht (sub_pos.mpr hab_gt)
          linarith [show a₁.2 - p.2 = t * (a₁.2 - b₁.2) by rw [hp2_eq]; linear_combination -a₁.2 * hst],
         hq_gt⟩

private lemma no_three_vert_through_point {a₁ b₁ a₂ b₂ a₃ b₃ p : ℝ × ℝ}
    (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂) (hne₃ : a₃ ≠ b₃)
    (hv₁ : a₁.1 = b₁.1) (hv₂ : a₂.1 = b₂.1) (hv₃ : a₃.1 = b₃.1)
    (hd₁₂ : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₂ b₂))
    (hd₁₃ : Disjoint (openSegment ℝ a₁ b₁) (openSegment ℝ a₃ b₃))
    (hd₂₃ : Disjoint (openSegment ℝ a₂ b₂) (openSegment ℝ a₃ b₃))
    (hp₁ : p ∈ segment ℝ a₁ b₁) (hp₂ : p ∈ segment ℝ a₂ b₂) (hp₃ : p ∈ segment ℝ a₃ b₃) :
    False := by
  obtain ⟨q₁, hq₁, hq₁ne⟩ := exists_vert_snd_ne hne₁ hv₁ hp₁
  obtain ⟨q₂, hq₂, hq₂ne⟩ := exists_vert_snd_ne hne₂ hv₂ hp₂
  obtain ⟨q₃, hq₃, hq₃ne⟩ := exists_vert_snd_ne hne₃ hv₃ hp₃
  rcases lt_or_gt_of_ne hq₁ne with h1 | h1 <;>
    rcases lt_or_gt_of_ne hq₂ne with h2 | h2 <;>
    rcases lt_or_gt_of_ne hq₃ne with h3 | h3
  · exact vert_not_both_below hv₁ hv₂ hd₁₂ hp₁ hp₂ hq₁ hq₂ ⟨h1, h2⟩
  · exact vert_not_both_below hv₁ hv₂ hd₁₂ hp₁ hp₂ hq₁ hq₂ ⟨h1, h2⟩
  · exact vert_not_both_below hv₁ hv₃ hd₁₃ hp₁ hp₃ hq₁ hq₃ ⟨h1, h3⟩
  · exact vert_not_both_above hv₂ hv₃ hd₂₃ hp₂ hp₃ hq₂ hq₃ ⟨h2, h3⟩
  · exact vert_not_both_below hv₂ hv₃ hd₂₃ hp₂ hp₃ hq₂ hq₃ ⟨h2, h3⟩
  · exact vert_not_both_above hv₁ hv₃ hd₁₃ hp₁ hp₃ hq₁ hq₃ ⟨h1, h3⟩
  · exact vert_not_both_above hv₁ hv₂ hd₁₂ hp₁ hp₂ hq₁ hq₂ ⟨h1, h2⟩
  · exact vert_not_both_above hv₁ hv₂ hd₁₂ hp₁ hp₂ hq₁ hq₂ ⟨h1, h2⟩

private lemma three_seg_common_vert {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ × ℝ}
    (hv₀ : a₀.1 = b₀.1) (hv₁ : a₁.1 = b₁.1) (hax₂ : a₂.1 = b₂.1 ∨ a₂.2 = b₂.2)
    (hi₀₁ : (segment ℝ a₀ b₀ ∩ segment ℝ a₁ b₁).Nonempty)
    (hi₀₂ : (segment ℝ a₀ b₀ ∩ segment ℝ a₂ b₂).Nonempty)
    (hi₁₂ : (segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂).Nonempty)
    (hd₀₁ : Disjoint (openSegment ℝ a₀ b₀) (openSegment ℝ a₁ b₁)) :
    ∃! p : ℝ × ℝ, p ∈ segment ℝ a₀ b₀ ∧ p ∈ segment ℝ a₁ b₁ ∧ p ∈ segment ℝ a₂ b₂ := by
  obtain ⟨p₀₁, hp₀₁_0, hp₀₁_1⟩ := hi₀₁
  obtain ⟨p₀₂, hp₀₂_0, hp₀₂_2⟩ := hi₀₂
  obtain ⟨p₁₂, hp₁₂_1, hp₁₂_2⟩ := hi₁₂
  have hx₀₁ : p₀₁.1 = a₀.1 := fst_eq_of_mem_segment_vert hv₀ hp₀₁_0
  have hx₀₂ : p₀₂.1 = a₀.1 := fst_eq_of_mem_segment_vert hv₀ hp₀₂_0
  have hx₁₀ : p₀₁.1 = a₁.1 := fst_eq_of_mem_segment_vert hv₁ hp₀₁_1
  have hx₁₂ : p₁₂.1 = a₁.1 := fst_eq_of_mem_segment_vert hv₁ hp₁₂_1
  have hp₀₁_2 : p₀₁ ∈ segment ℝ a₂ b₂ := by
    rcases hax₂ with _ | hh₂
    · have hbet : (p₀₂.2 ≤ p₀₁.2 ∧ p₀₁.2 ≤ p₁₂.2) ∨ (p₁₂.2 ≤ p₀₁.2 ∧ p₀₁.2 ≤ p₀₂.2) := by
        have hnb := vert_not_both_below hv₀ hv₁ hd₀₁ hp₀₁_0 hp₀₁_1 hp₀₂_0 hp₁₂_1
        have hna := vert_not_both_above hv₀ hv₁ hd₀₁ hp₀₁_0 hp₀₁_1 hp₀₂_0 hp₁₂_1
        rcases le_or_gt p₀₂.2 p₀₁.2 with h1 | h1
        · rcases le_or_gt p₀₁.2 p₁₂.2 with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · rcases lt_or_eq_of_le h1 with h1' | h1'
            · exact False.elim (hnb ⟨h1', h2⟩)
            · exact Or.inr ⟨le_of_lt h2, le_of_eq h1'.symm⟩
        · rcases le_or_gt p₁₂.2 p₀₁.2 with h2 | h2
          · exact Or.inr ⟨h2, le_of_lt h1⟩
          · exact False.elim (hna ⟨h1, h2⟩)
      exact (convex_segment a₂ b₂).segment_subset hp₀₂_2 hp₁₂_2
        (mem_segment_of_fst_eq_of_between (by linarith) (by linarith) hbet)
    · have hy02 : p₀₂.2 = a₂.2 := snd_eq_of_mem_segment_horiz hh₂ hp₀₂_2
      have hy12 : p₁₂.2 = a₂.2 := snd_eq_of_mem_segment_horiz hh₂ hp₁₂_2
      have heq : p₀₂ = p₁₂ := Prod.ext (by linarith) (by linarith)
      have hp02_1 : p₀₂ ∈ segment ℝ a₁ b₁ := heq ▸ hp₁₂_1
      have hsame : p₀₁ = p₀₂ := inter_subsingleton hd₀₁ hp₀₁_0 hp₀₁_1 hp₀₂_0 hp02_1
      exact hsame ▸ hp₀₂_2
  refine ⟨p₀₁, ⟨hp₀₁_0, hp₀₁_1, hp₀₁_2⟩, fun q ⟨hq₀, hq₁, _⟩ => ?_⟩
  exact inter_subsingleton hd₀₁ hq₀ hq₁ hp₀₁_0 hp₀₁_1

private lemma three_seg_common_horiz {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ × ℝ}
    (hh₀ : a₀.2 = b₀.2) (hh₁ : a₁.2 = b₁.2) (hax₂ : a₂.1 = b₂.1 ∨ a₂.2 = b₂.2)
    (hi₀₁ : (segment ℝ a₀ b₀ ∩ segment ℝ a₁ b₁).Nonempty)
    (hi₀₂ : (segment ℝ a₀ b₀ ∩ segment ℝ a₂ b₂).Nonempty)
    (hi₁₂ : (segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂).Nonempty)
    (hd₀₁ : Disjoint (openSegment ℝ a₀ b₀) (openSegment ℝ a₁ b₁)) :
    ∃! p : ℝ × ℝ, p ∈ segment ℝ a₀ b₀ ∧ p ∈ segment ℝ a₁ b₁ ∧ p ∈ segment ℝ a₂ b₂ := by
  have hi₀₁' : (segment ℝ a₀.swap b₀.swap ∩ segment ℝ a₁.swap b₁.swap).Nonempty := by
    obtain ⟨p, h1, h2⟩ := hi₀₁
    exact ⟨p.swap, mem_segment_swap.mpr h1, mem_segment_swap.mpr h2⟩
  have hi₀₂' : (segment ℝ a₀.swap b₀.swap ∩ segment ℝ a₂.swap b₂.swap).Nonempty := by
    obtain ⟨p, h1, h2⟩ := hi₀₂
    exact ⟨p.swap, mem_segment_swap.mpr h1, mem_segment_swap.mpr h2⟩
  have hi₁₂' : (segment ℝ a₁.swap b₁.swap ∩ segment ℝ a₂.swap b₂.swap).Nonempty := by
    obtain ⟨p, h1, h2⟩ := hi₁₂
    exact ⟨p.swap, mem_segment_swap.mpr h1, mem_segment_swap.mpr h2⟩
  obtain ⟨p, ⟨hp0, hp1, hp2⟩, huniq⟩ := three_seg_common_vert (a₀ := a₀.swap) (b₀ := b₀.swap)
    (a₁ := a₁.swap) (b₁ := b₁.swap) (a₂ := a₂.swap) (b₂ := b₂.swap)
    hh₀ hh₁ hax₂.symm hi₀₁' hi₀₂' hi₁₂' (disjoint_openSegment_swap hd₀₁)
  refine ⟨p.swap, ⟨?_, ?_, ?_⟩, fun q ⟨hq0, hq1, hq2⟩ => ?_⟩
  · rw [← mem_segment_swap, Prod.swap_swap]; exact hp0
  · rw [← mem_segment_swap, Prod.swap_swap]; exact hp1
  · rw [← mem_segment_swap, Prod.swap_swap]; exact hp2
  · have hqswap : q.swap = p :=
      huniq q.swap ⟨mem_segment_swap.mpr hq0, mem_segment_swap.mpr hq1, mem_segment_swap.mpr hq2⟩
    exact eq_of_swap_eq (hqswap.trans (Prod.swap_swap p).symm)

private lemma fin3_of_triple {a b : Fin 3 → ℝ × ℝ}
    (h : ∃! p : ℝ × ℝ, p ∈ segment ℝ (a 0) (b 0) ∧ p ∈ segment ℝ (a 1) (b 1) ∧
      p ∈ segment ℝ (a 2) (b 2)) :
    ∃! p : ℝ × ℝ, ∀ i : Fin 3, p ∈ segment ℝ (a i) (b i) := by
  obtain ⟨p, ⟨h0, h1, h2⟩, huniq⟩ := h
  refine ⟨p, fun ⟨k, hk⟩ => ?_, fun q hq => huniq q ⟨hq 0, hq 1, hq 2⟩⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | k + 3, hk => exact False.elim (by omega)

private lemma fin3_part (a b : Fin 3 → ℝ × ℝ)
    (hax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hint : ∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) :
    ∃! p : ℝ × ℝ, ∀ i : Fin 3, p ∈ segment ℝ (a i) (b i) := by
  refine fin3_of_triple ?_
  have hi01 := hint 0 1 (by decide)
  have hi02 := hint 0 2 (by decide)
  have hi12 := hint 1 2 (by decide)
  have hi10 := hint 1 0 (by decide)
  have hi20 := hint 2 0 (by decide)
  have hi21 := hint 2 1 (by decide)
  rcases hax 0 with hv0 | hh0 <;> rcases hax 1 with hv1 | hh1 <;> rcases hax 2 with hv2 | hh2
  · exact three_seg_common_vert hv0 hv1 (Or.inl hv2) hi01 hi02 hi12 (hdisj 0 1 (by decide))
  · exact three_seg_common_vert hv0 hv1 (Or.inr hh2) hi01 hi02 hi12 (hdisj 0 1 (by decide))
  · obtain ⟨p, ⟨h0, h2, h1⟩, hu⟩ :=
      three_seg_common_vert hv0 hv2 (Or.inr hh1) hi02 hi01 hi21 (hdisj 0 2 (by decide))
    exact ⟨p, ⟨h0, h1, h2⟩, fun q ⟨q0, q1, q2⟩ => hu q ⟨q0, q2, q1⟩⟩
  · obtain ⟨p, ⟨h1, h2, h0⟩, hu⟩ :=
      three_seg_common_horiz hh1 hh2 (Or.inl hv0) hi12 hi10 hi20 (hdisj 1 2 (by decide))
    exact ⟨p, ⟨h0, h1, h2⟩, fun q ⟨q0, q1, q2⟩ => hu q ⟨q1, q2, q0⟩⟩
  · obtain ⟨p, ⟨h1, h2, h0⟩, hu⟩ :=
      three_seg_common_vert hv1 hv2 (Or.inr hh0) hi12 hi10 hi20 (hdisj 1 2 (by decide))
    exact ⟨p, ⟨h0, h1, h2⟩, fun q ⟨q0, q1, q2⟩ => hu q ⟨q1, q2, q0⟩⟩
  · obtain ⟨p, ⟨h0, h2, h1⟩, hu⟩ :=
      three_seg_common_horiz hh0 hh2 (Or.inl hv1) hi02 hi01 hi21 (hdisj 0 2 (by decide))
    exact ⟨p, ⟨h0, h1, h2⟩, fun q ⟨q0, q1, q2⟩ => hu q ⟨q0, q2, q1⟩⟩
  · exact three_seg_common_horiz hh0 hh1 (Or.inl hv2) hi01 hi02 hi12 (hdisj 0 1 (by decide))
  · exact three_seg_common_horiz hh0 hh1 (Or.inr hh2) hi01 hi02 hi12 (hdisj 0 1 (by decide))

private lemma fin4_endpoint_vert {a b : Fin 4 → ℝ × ℝ} {p : ℝ × ℝ}
    (hne : ∀ i, a i ≠ b i)
    (hax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hdisj : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j)))
    (hp : ∀ i, p ∈ segment ℝ (a i) (b i))
    {i : Fin 4} (hi : (a i).1 = (b i).1) :
    p = a i ∨ p = b i := by
  by_cases hex : ∃ j : Fin 4, j ≠ i ∧ (a j).1 = (b j).1
  · rcases hex with ⟨j, hji, hvj⟩
    exact vert_inter_is_endpoint (hne i) (hne j) hi hvj (hdisj i j hji.symm) (hp i) (hp j)
  · push Not at hex
    have hhoriz : ∀ j : Fin 4, j ≠ i → (a j).2 = (b j).2 := fun j hji =>
      (hax j).resolve_left (hex j hji)
    have h3 : ∃ j₁ j₂ j₃ : Fin 4,
        j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ := by
      fin_cases i
      · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    rcases h3 with ⟨j₁, j₂, j₃, h1i, h2i, h3i, h12, h13, h23⟩
    exact False.elim (no_three_vert_through_point
      (a₁ := (a j₁).swap) (b₁ := (b j₁).swap)
      (a₂ := (a j₂).swap) (b₂ := (b j₂).swap)
      (a₃ := (a j₃).swap) (b₃ := (b j₃).swap)
      (p := p.swap)
      (fun h => hne j₁ (eq_of_swap_eq h))
      (fun h => hne j₂ (eq_of_swap_eq h))
      (fun h => hne j₃ (eq_of_swap_eq h))
      (hhoriz j₁ h1i) (hhoriz j₂ h2i) (hhoriz j₃ h3i)
      (disjoint_openSegment_swap (hdisj j₁ j₂ h12))
      (disjoint_openSegment_swap (hdisj j₁ j₃ h13))
      (disjoint_openSegment_swap (hdisj j₂ j₃ h23))
      (mem_segment_swap.mpr (hp j₁))
      (mem_segment_swap.mpr (hp j₂))
      (mem_segment_swap.mpr (hp j₃)))

private lemma main_proof :
    (∀ a b : Fin 3 → ℝ × ℝ,
      (∀ i, a i ≠ b i) →
      (∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2) →
      (∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) →
      ∃! p : ℝ × ℝ, ∀ i, p ∈ segment ℝ (a i) (b i)) ∧
    (∀ a b : Fin 4 → ℝ × ℝ,
      (∀ i, a i ≠ b i) →
      (∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2) →
      (∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) →
      ∃ p : ℝ × ℝ, (∀ i, p ∈ segment ℝ (a i) (b i) ∧ (p = a i ∨ p = b i)) ∧
        ∀ q : ℝ × ℝ, (∀ i, q ∈ segment ℝ (a i) (b i)) → q = p) := by
  refine ⟨fun a b _ hax hint hdisj => fin3_part a b hax hint hdisj,
    fun a b hne hax hint hdisj => ?_⟩
  let idx1 : Fin 3 → Fin 4 := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let idx2 : Fin 3 → Fin 4 := fun i => ⟨if i.val = 2 then 3 else i.val, by
    have := i.isLt; split_ifs <;> omega⟩
  have hidx1_inj : Function.Injective idx1 := fun _ _ h => Fin.ext (congrArg (fun x : Fin 4 => x.val) h)
  have hidx2_inj : Function.Injective idx2 := by
    intro i j h
    have hv : (idx2 i).val = (idx2 j).val := congr_arg Fin.val h
    dsimp only [idx2] at hv
    exact Fin.ext (by split_ifs at hv <;> omega)
  obtain ⟨p, hp1, _⟩ := fin3_part (a ∘ idx1) (b ∘ idx1)
    (fun i => hax (idx1 i))
    (fun i j hij => hint (idx1 i) (idx1 j) (fun h => hij (hidx1_inj h)))
    (fun i j hij => hdisj (idx1 i) (idx1 j) (fun h => hij (hidx1_inj h)))
  obtain ⟨p', hp2, _⟩ := fin3_part (a ∘ idx2) (b ∘ idx2)
    (fun i => hax (idx2 i))
    (fun i j hij => hint (idx2 i) (idx2 j) (fun h => hij (hidx2_inj h)))
    (fun i j hij => hdisj (idx2 i) (idx2 j) (fun h => hij (hidx2_inj h)))
  have hpp' : p' = p := inter_subsingleton (hdisj 0 1 (by decide)) (hp2 0) (hp2 1) (hp1 0) (hp1 1)
  have hp_all : ∀ i : Fin 4, p ∈ segment ℝ (a i) (b i) := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact hp1 0
    | 1, _ => exact hp1 1
    | 2, _ => exact hp1 2
    | 3, _ => exact hpp' ▸ hp2 2
    | k + 4, hk => exact False.elim (by omega)
  refine ⟨p, fun i => ⟨hp_all i, ?_⟩,
    fun q hq => inter_subsingleton (hdisj 0 1 (by decide)) (hq 0) (hq 1) (hp_all 0) (hp_all 1)⟩
  rcases hax i with hvi | hhi
  · exact fin4_endpoint_vert hne hax hdisj hp_all hvi
  · have hswap := fin4_endpoint_vert
      (a := fun k => (a k).swap) (b := fun k => (b k).swap) (p := p.swap)
      (fun k h => hne k (eq_of_swap_eq h))
      (fun k => (hax k).symm)
      (fun j k hjk => disjoint_openSegment_swap (hdisj j k hjk))
      (fun k => mem_segment_swap.mpr (hp_all k))
      hhi
    rcases hswap with h | h
    · exact Or.inl (eq_of_swap_eq h)
    · exact Or.inr (eq_of_swap_eq h)

end OMA.Sub6B56_Arxiv261005838

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main :=
  OMA.Sub6B56_Arxiv261005838.main_proof
