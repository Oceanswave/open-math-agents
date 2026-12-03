import OMAReductions.R_mo_217404_R1

open Finset

-- The fraction of the j-th unit interval filled by cumulative mass x.
private noncomputable def fill (x : ℝ) (j : ℕ) := min x (j+1) - min x j

private lemma fill_mono {x y : ℝ} (h : x ≤ y) (j : ℕ) : fill x j ≤ fill y j := by
  simp only [fill, min_def]
  split_ifs <;> linarith

private lemma sum_steps {n : ℕ} (f : Fin (n+1) → ℝ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

private lemma sum_fill {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : x ≤ n) :
    ∑ j : Fin n, fill x j = x := by
  simpa [fill, min_eq_left hn, min_eq_right hx] using
    (sum_steps (fun k : Fin (n+1) => min x (k.val : ℝ)))

private lemma supportedMatching {T S : Type} [Fintype T] [Fintype S]
    (mass : T → S → ℝ) (h : ∀ t s, 0 ≤ mass t s)
    (rows : ∀ t, ∑ s, mass t s = 1) (cols : ∀ s, ∑ t, mass t s = 1)
    (size : Fintype.card T = Fintype.card S) : ∃ e : T ≃ S, ∀ t, 0 < mass t (e t) := by
  classical
  let support (t : T) := univ.filter (fun s => mass t s ≠ 0)
  have localSum (t : T) : ∑ s ∈ support t, mass t s = 1 := by
    rw [← rows t]; apply sum_subset (filter_subset _ _)
    intro s _ hs; simpa [support] using hs
  have hall (A : Finset T) : A.card ≤ (A.biUnion support).card := by
    have left : ∑ t ∈ A, ∑ s ∈ support t, mass t s = (A.card : ℝ) := by simp [localSum]
    have right : ∑ t, ∑ s ∈ A.biUnion support, mass t s = ((A.biUnion support).card : ℝ) := by
      rw [sum_comm]; simp [cols]
    suffices (A.card : ℝ) ≤ ((A.biUnion support).card : ℝ) by exact_mod_cast this
    rw [← left, ← right]
    trans ∑ t ∈ A, ∑ s ∈ A.biUnion support, mass t s
    · exact sum_le_sum fun t ht => sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem support ht)
        (fun _ _ _ => h _ _)
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => h _ _))
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' support).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,size⟩),
    fun t => lt_of_le_of_ne (h _ _) (Ne.symm (mem_filter.mp (hs t)).2)⟩

theorem OMA.solution : OMA.R_mo_217404_R1.H2 := by
  classical
  intro m _ V mono zero top total
  let T := Fin (12*m)
  let S := Fin 4 × Fin (3*m)
  have bounds (i : Fin 4) (k : Fin (12*m+1)) : 0 ≤ V i k ∧ V i k ≤ (3*m : ℕ) := by
    constructor
    · rw [← zero i]; exact mono i (Fin.zero_le k)
    · simpa [top] using mono i (Fin.le_last k)
  let mass (t : T) (s : S) := fill (V s.1 t.succ) s.2.val - fill (V s.1 t.castSucc) s.2.val
  have hmass (t : T) (s : S) : 0 ≤ mass t s :=
    sub_nonneg.mpr (fill_mono (mono _ (Fin.castSucc_le_succ _)) _)
  have rows (t : T) : ∑ s, mass t s = 1 := by
    change ∑ s : Fin 4 × Fin (3*m), mass t s = 1
    rw [Fintype.sum_prod_type]
    simp only [mass, sum_sub_distrib, sum_fill (bounds _ _).1 (bounds _ _).2, total,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    ring
  have cols (s : S) : ∑ t, mass t s = 1 := by
    change ∑ t : Fin (12*m), (fill (V s.1 t.succ) s.2.val - fill (V s.1 t.castSucc) s.2.val) = 1
    rw [sum_steps (fun k => fill (V s.1 k) s.2.val), top, zero]
    have hs : (s.2.val : ℝ) + 1 ≤ 3 * (m : ℝ) := by exact_mod_cast s.2.isLt
    have hz : 0 ≤ (s.2.val : ℝ) := by positivity
    simp [fill, min_def]; split_ifs <;> linarith
  obtain ⟨e, positive⟩ := supportedMatching mass hmass rows cols (by simp [T,S]; omega)
  let w (t : T) := (e t).1
  have early (t : T) : ((e t).2.val : ℝ) < V (w t) t.succ := by
    have h := positive t
    change fill (V (w t) t.succ) (e t).2.val - fill (V (w t) t.castSucc) (e t).2.val > 0 at h
    by_contra! hn
    have hm := mono (w t) (Fin.castSucc_le_succ t)
    simp only [fill, min_def] at h
    split_ifs at h <;> linarith
  have late (t : T) : V (w t) t.castSucc < ((e t).2.val : ℝ) + 1 := by
    have h := positive t
    change fill (V (w t) t.succ) (e t).2.val - fill (V (w t) t.castSucc) (e t).2.val > 0 at h
    by_contra! hn
    have hm := mono (w t) (Fin.castSucc_le_succ t)
    simp only [fill, min_def] at h
    split_ifs at h <;> linarith
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hh := Fintype.card_congr (e.subtypeEquiv (p := fun t => w t = i)
      (q := fun s => s.1 = i) (fun _ => Iff.rfl))
    let fiber : {s : S // s.1 = i} ≃ Fin (3*m) :=
      { toFun := fun s => s.val.2
        invFun := fun j => ⟨(i,j),rfl⟩
        left_inv := fun s => Subtype.ext (Prod.ext s.property.symm rfl)
        right_inv := fun _ => rfl }
    simpa [Fintype.card_subtype] using hh.trans (Fintype.card_congr fiber)
  · intro i k
    let A := univ.filter (fun t : T => t.val < k.val ∧ w t = i)
    have upper : A.card ≤ ⌈V i k⌉₊ := by
      rw [← card_range ⌈V i k⌉₊]
      apply card_le_card_of_injOn (fun t : T => (e t).2.val)
      · intro t ht
        obtain ⟨hlt,hcol⟩ := (mem_filter.mp ht).2
        apply mem_range.mpr
        apply Nat.lt_ceil.mpr
        have hv := early t
        rw [hcol] at hv
        exact hv.trans_le (mono i (show t.succ ≤ k from hlt))
      · intro a ha b hb hab
        apply e.injective
        exact Prod.ext (((mem_filter.mp ha).2.2).trans (mem_filter.mp hb).2.2.symm) (Fin.ext hab)
    have hfloor : ⌊V i k⌋₊ ≤ 3*m := Nat.floor_le_of_le (bounds i k).2
    let slot (j : Fin ⌊V i k⌋₊) : S := (i, ⟨j.val, j.isLt.trans_le hfloor⟩)
    have lower : ⌊V i k⌋₊ ≤ A.card := by
      have hh : (univ : Finset (Fin ⌊V i k⌋₊)).card ≤ A.card := by
        apply card_le_card_of_injOn (fun j => e.symm (slot j))
        · intro j _
          let t := e.symm (slot j)
          have he : e t = slot j := e.apply_symm_apply _
          have hc : w t = i := congrArg Prod.fst he
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_, hc⟩
          change t.val < k.val
          by_contra! hk
          have hv := late t
          rw [hc,he] at hv
          have hmono := mono i (show k ≤ t.castSucc from hk)
          have hj : (j.val : ℝ) + 1 ≤ (⌊V i k⌋₊ : ℝ) := by exact_mod_cast j.isLt
          change V i t.castSucc < (j.val : ℝ) + 1 at hv
          linarith [Nat.floor_le (bounds i k).1]
        · intro a _ b _ he
          exact Fin.ext (congrArg (fun s : S => s.2.val) (e.symm.injective he))
      simpa using hh
    change |(A.card : ℝ) - V i k| ≤ 1
    have hu : (A.card : ℝ) ≤ (⌈V i k⌉₊ : ℝ) := by exact_mod_cast upper
    have hl : (⌊V i k⌋₊ : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast lower
    rw [abs_le]
    constructor <;> linarith [Nat.lt_floor_add_one (V i k), Nat.ceil_lt_add_one (bounds i k).1]
