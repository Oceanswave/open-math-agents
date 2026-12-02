import OMAReductions.R_Erdos99_erdos_99_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Planar Triangle-Free Unit-Distance Edge Bound (`Erdos99.erdos_99.R3.H1`)

We prove that any 1-separated, triangle-free finite point set `A ⊆ ℝ²` of cardinality `n ≥ 3`
has at most `4 * n - 8` ordered unit-distance pairs (`|E| ≤ 2 * n - 4` undirected edges), via a
zero-topology sweep-line potential:

1. Pick a linear shear `x(q) = q 0 + c * q 1` injective on `A` and sort `A` as `p 0, ..., p (n - 1)`
   by increasing `x`-coordinate.
2. Using `OMA.R_Erdos99_erdos_99_R3.unit_segments_disjoint` and `dist_add_dist_of_mem_segment`, no
   vertex lies in the interior of a unit edge and no two unit edges cross, so the vertical ordering
   of active edges crossing each slab is well-defined and invariant across slabs.
3. For vertically adjacent active edges `e₁, e₂`, define the static gap potential `ψ(e₁, e₂) ∈ {-1, 0, 1}`
   (`-1` if `e₁.1 = e₂.1`, `0` if their left endpoints are adjacent, `+1` otherwise) and let `Φ(i)`
   be the sum of `ψ` across the `i`-th slab.
4. Crossing vertex `k` replaces `L_k` by `R_k` between unchanged passing blocks `B_k` and `T_k`.
   Triangle-freeness forces `ψ = 1` on every closing gap in `L_k` and `ψ(b, r) - ψ(b, l) ≤ 1` on
   continuing boundary gaps, yielding nonnegative savings `s(k) = 4 - (Φ(k + 1) - Φ(k) + |L_k| + |R_k|)`
   with `s(0) ≥ 3`, `s(n - 1) ≥ 3`, `s(k) ≥ 1` on the lower/upper envelope, and `s(k) ≥ 2` at
   envelope endpoints or empty-passing vertices.
5. Tracing the extremal edges out of `p 0` forces `∑ k, s(k) ≥ 8` (else forming a triangle
   `(p 0, p v, p (n - 1))`). Since `Φ(0) = Φ(n) = 0`, telescoping gives `4 * n - 2 * |E| ≥ 8`.
-/

namespace OMA.Erdos99Euler

open EuclideanGeometry
open scoped Classical

/- ### Part 1: Strictly sorted lists from injective real keys -/

private noncomputable def insertBy {α : Type*} (f : α → ℝ) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if f a < f b then a :: b :: bs else b :: insertBy f a bs

private lemma mem_insertBy {α : Type*} (f : α → ℝ) (a : α) (L : List α) (x : α) :
    x ∈ insertBy f a L ↔ x = a ∨ x ∈ L := by
  induction L with
  | nil => simp [insertBy]
  | cons b bs ih =>
    simp only [insertBy]; split_ifs
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private lemma pairwise_insertBy {α : Type*} (f : α → ℝ) (a : α) (L : List α)
    (hL : L.Pairwise (fun x y => f x < f y)) (hne : ∀ b ∈ L, f a ≠ f b) :
    (insertBy f a L).Pairwise (fun x y => f x < f y) := by
  induction L with
  | nil => simp [insertBy]
  | cons b bs ih =>
    simp only [insertBy]; obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hL
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hL⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact lt_trans hlt (hb x hx)
    · have hba : f b < f a := lt_of_le_of_ne (le_of_not_gt hlt) (hne b List.mem_cons_self).symm
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
        ih hbs (fun x hx => hne x (List.mem_cons_of_mem b hx))⟩
      rcases (mem_insertBy f a bs x).mp hx with rfl | hx
      · exact hba
      · exact hb x hx

private lemma exists_sorted_list {α : Type*} (S : Finset α) (f : α → ℝ) (hinj : Set.InjOn f S) :
    ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧ L.Pairwise (fun x y => f x < f y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  | @insert a S ha ih =>
    obtain ⟨L, _, hmem, hpair⟩ := ih (hinj.mono (Finset.subset_insert a S))
    have hne : ∀ b ∈ L, f a ≠ f b := fun b hb heq => by
      have hbS : b ∈ S := (hmem b).mp hb
      exact ha (by rw [hinj (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hbS) heq]; exact hbS)
    have hpair' := pairwise_insertBy f a L hpair hne
    exact ⟨insertBy f a L, hpair'.imp (fun h heq => by rw [heq] at h; exact lt_irrefl _ h),
      fun x => by rw [mem_insertBy, hmem, Finset.mem_insert], hpair'⟩

private lemma sorted_list_unique {α : Type*} {f : α → ℝ} :
    ∀ {L₁ L₂ : List α}, (∀ x, x ∈ L₁ ↔ x ∈ L₂) →
      L₁.Pairwise (fun x y => f x < f y) → L₂.Pairwise (fun x y => f x < f y) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, hmem, _, _ => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], hmem, _, _ => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: as, b :: bs, hmem, h1, h2 => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp h1; obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h2
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_as
        · rfl
        · exact absurd (lt_trans (ha b hb_as) (hb a ha_bs)) (lt_irrefl _)
    subst hab
    have hmem' : ∀ x, x ∈ as ↔ x ∈ bs := fun x =>
      ⟨fun hx => (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
          (fun h => lt_irrefl _ (h ▸ ha x hx)),
       fun hx => (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
          (fun h => lt_irrefl _ (h ▸ hb x hx))⟩
    rw [sorted_list_unique hmem' has hbs]

private lemma length_eq_card_of_mem {α : Type*} {L : List α} {S : Finset α}
    (hnodup : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ S) : L.length = S.card := by
  have heq : L.toFinset = S := by ext x; rw [List.mem_toFinset, hmem]
  rw [← heq, List.toFinset_card_of_nodup hnodup]

/- ### Part 2: Static gap potential and local vertex savings -/

private noncomputable def psi {n : ℕ} (E : Finset (Fin n × Fin n)) (e₁ e₂ : Fin n × Fin n) : ℤ :=
  if e₁.1 = e₂.1 then -1 else if (e₁.1, e₂.1) ∈ E ∨ (e₂.1, e₁.1) ∈ E then 0 else 1

private noncomputable def phi {n : ℕ} (E : Finset (Fin n × Fin n)) : List (Fin n × Fin n) → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: t => psi E a b + phi E (b :: t)

private noncomputable def edgeJoin {n : ℕ} (E : Finset (Fin n × Fin n)) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: _ => psi E ((a :: as).getLast (List.cons_ne_nil a as)) b

private def isNonempty {α : Type*} : List α → ℤ
  | [] => 0
  | _ :: _ => 1

private lemma psi_bounds {n : ℕ} (E : Finset (Fin n × Fin n)) (a b : Fin n × Fin n) :
    -1 ≤ psi E a b ∧ psi E a b ≤ 1 := by
  unfold psi; split_ifs <;> omega

private lemma psi_symm {n : ℕ} (E : Finset (Fin n × Fin n)) (a b : Fin n × Fin n) :
    psi E a b = psi E b a := by
  unfold psi
  by_cases h : a.1 = b.1
  · simp [h]
  · simp [h, Ne.symm h, or_comm]

private lemma phi_append {n : ℕ} (E : Finset (Fin n × Fin n)) (xs ys : List (Fin n × Fin n)) :
    phi E (xs ++ ys) = phi E xs + edgeJoin E xs ys + phi E ys := by
  induction xs with
  | nil => simp [phi, edgeJoin]
  | cons a as ih =>
    cases as with
    | nil => cases ys <;> simp [phi, edgeJoin]
    | cons a' as' =>
      change phi E (a :: ((a' :: as') ++ ys)) = _
      have hcons : phi E (a :: ((a' :: as') ++ ys)) = psi E a a' + phi E ((a' :: as') ++ ys) := rfl
      have hxs : phi E (a :: a' :: as') = psi E a a' + phi E (a' :: as') := rfl
      have hjoin : edgeJoin E (a :: a' :: as') ys = edgeJoin E (a' :: as') ys := by
        cases ys with
        | nil => rfl
        | cons _ _ => simp only [edgeJoin, List.getLast_cons (List.cons_ne_nil a' as')]
      rw [hcons, ih, hxs, hjoin]; ring

private lemma phi_three_nil {n : ℕ} (E : Finset (Fin n × Fin n)) (B T : List (Fin n × Fin n)) :
    phi E (B ++ [] ++ T) = phi E B + edgeJoin E B T + phi E T := by
  simp [phi_append]

private lemma phi_three_cons {n : ℕ} (E : Finset (Fin n × Fin n))
    (B : List (Fin n × Fin n)) (m : Fin n × Fin n) (ms T : List (Fin n × Fin n)) :
    phi E (B ++ (m :: ms) ++ T) =
      phi E B + edgeJoin E B (m :: ms) + phi E (m :: ms) + edgeJoin E (m :: ms) T + phi E T := by
  rw [List.append_assoc, phi_append, phi_append]
  have h1 : edgeJoin E B ((m :: ms) ++ T) = edgeJoin E B (m :: ms) := by cases B <;> rfl
  rw [h1]; ring

private lemma phi_L {n : ℕ} {E : Finset (Fin n × Fin n)} {k : Fin n}
    (htri : ∀ a b c : Fin n, (a, b) ∈ E → (b, c) ∈ E → (a, c) ∉ E)
    {L : List (Fin n × Fin n)} (hnodup : L.Nodup)
    (hL : ∀ e ∈ L, e ∈ E ∧ e.2 = k) (hne : L ≠ []) :
    phi E L = (L.length : ℤ) - 1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [phi]
    | cons b bs =>
      have hne' : a ≠ b := fun h =>
        (List.nodup_cons.mp hnodup).1 (by rw [h]; exact List.mem_cons_self)
      have ha := hL a List.mem_cons_self
      have hb := hL b (List.mem_cons_of_mem a List.mem_cons_self)
      have haE : (a.1, k) ∈ E := by rw [← ha.2]; exact ha.1
      have hbE : (b.1, k) ∈ E := by rw [← hb.2]; exact hb.1
      have hab1 : a.1 ≠ b.1 := fun h => hne' (Prod.ext h (ha.2.trans hb.2.symm))
      have hnadj : ¬ ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) := fun h =>
        h.elim (fun h' => htri a.1 b.1 k h' hbE haE) (fun h' => htri b.1 a.1 k h' haE hbE)
      have hpsi : psi E a b = 1 := by simp [psi, hab1, hnadj]
      have hih := ih (List.nodup_cons.mp hnodup).2
        (fun e he => hL e (List.mem_cons_of_mem a he)) (List.cons_ne_nil b bs)
      change psi E a b + phi E (b :: bs) = _
      rw [hpsi, hih]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma phi_R {n : ℕ} {E : Finset (Fin n × Fin n)} {k : Fin n}
    {R : List (Fin n × Fin n)} (hR : ∀ e ∈ R, e.1 = k) (hne : R ≠ []) :
    phi E R = -((R.length : ℤ) - 1) := by
  induction R with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [phi]
    | cons b bs =>
      have hpsi : psi E a b = -1 := by
        simp [psi, hR a List.mem_cons_self, hR b (List.mem_cons_of_mem a List.mem_cons_self)]
      have hih := ih (fun e he => hR e (List.mem_cons_of_mem a he)) (List.cons_ne_nil b bs)
      change psi E a b + phi E (b :: bs) = _
      rw [hpsi, hih]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma psi_step_le_one {n : ℕ} {E : Finset (Fin n × Fin n)} {k : Fin n}
    (hlt : ∀ e ∈ E, e.1 < e.2) {b l r : Fin n × Fin n}
    (hlE : l ∈ E) (hl2 : l.2 = k) (hr1 : r.1 = k) :
    psi E b r - psi E b l ≤ 1 := by
  by_cases h : b.1 = l.1
  · have hne : b.1 ≠ r.1 := by have := hlt l hlE; rw [h, hr1, ← hl2]; exact ne_of_lt this
    have hadj : (b.1, r.1) ∈ E ∨ (r.1, b.1) ∈ E := Or.inl (by rw [h, hr1, ← hl2]; exact hlE)
    have h1 : psi E b l = -1 := by simp [psi, h]
    have h2 : psi E b r = 0 := by simp [psi, hne, hadj]
    omega
  · have h1 : 0 ≤ psi E b l := by unfold psi; rw [if_neg h]; split_ifs <;> omega
    have h2 : psi E b r ≤ 1 := (psi_bounds E b r).2
    omega

private lemma vertex_cost_le {n : ℕ} {E : Finset (Fin n × Fin n)} {k : Fin n}
    (hlt : ∀ e ∈ E, e.1 < e.2)
    (htri : ∀ a b c : Fin n, (a, b) ∈ E → (b, c) ∈ E → (a, c) ∉ E)
    (B L R T : List (Fin n × Fin n))
    (hLnodup : L.Nodup) (hL : ∀ e ∈ L, e ∈ E ∧ e.2 = k) (hR : ∀ e ∈ R, e.1 = k) :
    phi E (B ++ R ++ T) - phi E (B ++ L ++ T) + (L.length : ℤ) + (R.length : ℤ) ≤
      match L, R with
      | [], [] => 0
      | [], _ :: _ => 1 + isNonempty B + isNonempty T + isNonempty B * isNonempty T
      | _ :: _, [] => 1 + isNonempty B + isNonempty T + isNonempty B * isNonempty T
      | _ :: _, _ :: _ => 2 + isNonempty B + isNonempty T := by
  cases L with
  | nil =>
    cases R with
    | nil => simp
    | cons r rs =>
      rw [phi_three_nil, phi_three_cons, phi_R hR (List.cons_ne_nil r rs)]
      cases B with
      | nil =>
        cases T with
        | nil => dsimp only [edgeJoin, isNonempty, List.length_nil]; omega
        | cons t ts =>
          dsimp only [edgeJoin, isNonempty, List.length_nil]
          have := psi_bounds E ((r :: rs).getLast (List.cons_ne_nil r rs)) t; omega
      | cons b bs =>
        cases T with
        | nil =>
          dsimp only [edgeJoin, isNonempty, List.length_nil]
          have := psi_bounds E ((b :: bs).getLast (List.cons_ne_nil b bs)) r; omega
        | cons t ts =>
          dsimp only [edgeJoin, isNonempty, List.length_nil]
          have := psi_bounds E ((b :: bs).getLast (List.cons_ne_nil b bs)) r
          have := psi_bounds E ((r :: rs).getLast (List.cons_ne_nil r rs)) t
          have := psi_bounds E ((b :: bs).getLast (List.cons_ne_nil b bs)) t; omega
  | cons l ls =>
    cases R with
    | nil =>
      rw [phi_three_nil, phi_three_cons, phi_L htri hLnodup hL (List.cons_ne_nil l ls)]
      cases B with
      | nil =>
        cases T with
        | nil => dsimp only [edgeJoin, isNonempty, List.length_nil]; omega
        | cons t ts =>
          dsimp only [edgeJoin, isNonempty, List.length_nil]
          have := psi_bounds E ((l :: ls).getLast (List.cons_ne_nil l ls)) t; omega
      | cons b bs =>
        cases T with
        | nil =>
          dsimp only [edgeJoin, isNonempty, List.length_nil]
          have := psi_bounds E ((b :: bs).getLast (List.cons_ne_nil b bs)) l; omega
        | cons t ts =>
          dsimp only [edgeJoin, isNonempty, List.length_nil]
          have := psi_bounds E ((b :: bs).getLast (List.cons_ne_nil b bs)) l
          have := psi_bounds E ((l :: ls).getLast (List.cons_ne_nil l ls)) t
          have := psi_bounds E ((b :: bs).getLast (List.cons_ne_nil b bs)) t; omega
    | cons r rs =>
      rw [phi_three_cons, phi_three_cons, phi_L htri hLnodup hL (List.cons_ne_nil l ls),
        phi_R hR (List.cons_ne_nil r rs)]
      have hl0 := hL l List.mem_cons_self; have hr0 := hR r List.mem_cons_self
      have hll := hL ((l :: ls).getLast (List.cons_ne_nil l ls)) (List.getLast_mem _)
      have hrl := hR ((r :: rs).getLast (List.cons_ne_nil r rs)) (List.getLast_mem _)
      cases B with
      | nil =>
        cases T with
        | nil => dsimp only [edgeJoin, isNonempty]; omega
        | cons t ts =>
          dsimp only [edgeJoin, isNonempty]
          have hst : psi E ((r :: rs).getLast (List.cons_ne_nil r rs)) t -
              psi E ((l :: ls).getLast (List.cons_ne_nil l ls)) t ≤ 1 := by
            rw [psi_symm E _ t, psi_symm E _ t]; exact psi_step_le_one hlt hll.1 hll.2 hrl
          omega
      | cons b bs =>
        cases T with
        | nil =>
          dsimp only [edgeJoin, isNonempty]
          have := psi_step_le_one hlt hl0.1 hl0.2 hr0
            (b := (b :: bs).getLast (List.cons_ne_nil b bs)); omega
        | cons t ts =>
          dsimp only [edgeJoin, isNonempty]
          have := psi_step_le_one hlt hl0.1 hl0.2 hr0
            (b := (b :: bs).getLast (List.cons_ne_nil b bs))
          have hst : psi E ((r :: rs).getLast (List.cons_ne_nil r rs)) t -
              psi E ((l :: ls).getLast (List.cons_ne_nil l ls)) t ≤ 1 := by
            rw [psi_symm E _ t, psi_symm E _ t]; exact psi_step_le_one hlt hll.1 hll.2 hrl
          omega

private lemma vertex_savings_of_cost {α : Type*} {B L R T : List α} {c : ℤ}
    (hc : c ≤ match L, R with
      | [], [] => 0
      | [], _ :: _ => 1 + isNonempty B + isNonempty T + isNonempty B * isNonempty T
      | _ :: _, [] => 1 + isNonempty B + isNonempty T + isNonempty B * isNonempty T
      | _ :: _, _ :: _ => 2 + isNonempty B + isNonempty T) :
    0 ≤ 4 - c ∧
    (B = [] → T = [] → (L = [] ∨ R = []) → 3 ≤ 4 - c) ∧
    ((B = [] ∨ T = []) → 1 ≤ 4 - c) ∧
    ((B = [] ∨ T = []) → (L = [] ∨ R = []) → 2 ≤ 4 - c) ∧
    (B = [] → T = [] → 2 ≤ 4 - c) := by
  cases L <;> cases R <;> cases B <;> cases T <;> (try dsimp only [isNonempty] at hc) <;>
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/- ### Part 3: Linear shear and straight-line edge height geometry -/

private lemma exists_injective_shear (A : Finset ℝ²) :
    ∃ c : ℝ, Set.InjOn (fun q : ℝ² => q 0 + c * q 1) A := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    ((A ×ˢ A).image (fun z => -(z.1 0 - z.2 0) / (z.1 1 - z.2 1)))
  refine ⟨c, fun p hp q hq heq => ?_⟩
  dsimp only at heq
  by_cases h1 : p 1 = q 1
  · rw [h1] at heq
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨by linarith, h1⟩)
  · exfalso; apply hc
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr h1)]; linear_combination -heq

private noncomputable def segPt {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (e : Fin n × Fin n) (t : ℝ) : ℝ² :=
  let r := (t - (p e.1 0 + c * p e.1 1)) / ((p e.2 0 + c * p e.2 1) - (p e.1 0 + c * p e.1 1))
  (1 - r) • p e.1 + r • p e.2

private noncomputable def hgt {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (e : Fin n × Fin n) (t : ℝ) : ℝ :=
  segPt c p e t 1

private lemma x_segPt {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) {e : Fin n × Fin n}
    (hdx : (p e.2 0 + c * p e.2 1) - (p e.1 0 + c * p e.1 1) ≠ 0) (t : ℝ) :
    segPt c p e t 0 + c * segPt c p e t 1 = t := by
  dsimp only [segPt]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination div_mul_cancel₀ (t - (p e.1 0 + c * p e.1 1)) hdx

private lemma segPt_left {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (e : Fin n × Fin n) :
    segPt c p e (p e.1 0 + c * p e.1 1) = p e.1 := by
  dsimp only [segPt]; rw [sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]

private lemma segPt_right {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) {e : Fin n × Fin n}
    (hdx : (p e.2 0 + c * p e.2 1) - (p e.1 0 + c * p e.1 1) ≠ 0) :
    segPt c p e (p e.2 0 + c * p e.2 1) = p e.2 := by
  dsimp only [segPt]; rw [div_self hdx, sub_self, zero_smul, one_smul, zero_add]

private lemma segPt_mem_segment {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) {e : Fin n × Fin n} {t : ℝ}
    (h1 : p e.1 0 + c * p e.1 1 ≤ t) (h2 : t ≤ p e.2 0 + c * p e.2 1)
    (hdx : 0 < (p e.2 0 + c * p e.2 1) - (p e.1 0 + c * p e.1 1)) :
    segPt c p e t ∈ segment ℝ (p e.1) (p e.2) := by
  let r := (t - (p e.1 0 + c * p e.1 1)) / ((p e.2 0 + c * p e.2 1) - (p e.1 0 + c * p e.1 1))
  exact ⟨1 - r, r, sub_nonneg.mpr ((div_le_one hdx).mpr (by linarith)),
    div_nonneg (by linarith) hdx.le, by ring, rfl⟩

private lemma hgt_affine {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (e : Fin n × Fin n) (u v α : ℝ) :
    hgt c p e ((1 - α) * u + α * v) = (1 - α) * hgt c p e u + α * hgt c p e v := by
  dsimp only [hgt, segPt]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

private lemma eq_of_xy_eq (c : ℝ) {q₁ q₂ : ℝ²}
    (h0 : q₁ 0 + c * q₁ 1 = q₂ 0 + c * q₂ 1) (h1 : q₁ 1 = q₂ 1) : q₁ = q₂ := by
  rw [h1] at h0
  exact PiLp.ext (Fin.forall_fin_two.2 ⟨by linarith, h1⟩)

private lemma unit_ray_unique {r₁ r₂ : ℝ} {v₁ v₂ : ℝ²}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn₁ : ‖v₁‖ = 1) (hn₂ : ‖v₂‖ = 1) (heq : r₁ • v₁ = r₂ • v₂) :
    v₁ = v₂ := by
  have hr : r₁ = r₂ := by
    have := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
      hn₁, hn₂, mul_one, mul_one] at this; exact this
  rw [← hr] at heq
  simpa only [inv_smul_smul₀ hr₁.ne'] using congrArg (fun v : ℝ² => r₁⁻¹ • v) heq

/- ### Part 4: Main theorem via sweep-line potential -/

private abbrev sx (c : ℝ) (q : ℝ²) : ℝ := q 0 + c * q 1
private abbrev sy (q : ℝ²) : ℝ := q 1

private abbrev activeE {n : ℕ} (E : Finset (Fin n × Fin n)) (i : ℕ) : Finset (Fin n × Fin n) :=
  E.filter (fun e => e.1.val < i ∧ i ≤ e.2.val)

private noncomputable abbrev SidekE {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (E : Finset (Fin n × Fin n))
    (sgn : ℝ) (k : Fin n) : Finset (Fin n × Fin n) :=
  E.filter (fun e => e.1 < k ∧ k < e.2 ∧ sgn * hgt c p e (sx c (p k)) < sgn * sy (p k))

private abbrev LkE {n : ℕ} (E : Finset (Fin n × Fin n)) (k : Fin n) : Finset (Fin n × Fin n) :=
  E.filter (fun e => e.2 = k)

private abbrev RkE {n : ℕ} (E : Finset (Fin n × Fin n)) (k : Fin n) : Finset (Fin n × Fin n) :=
  E.filter (fun e => e.1 = k)

private noncomputable abbrev savE {n : ℕ} (E : Finset (Fin n × Fin n)) (slist : ℕ → List (Fin n × Fin n))
    (k : Fin n) : ℤ :=
  4 - (phi E (slist (k.val + 1)) - phi E (slist k.val) + ((LkE E k).card : ℤ) + ((RkE E k).card : ℤ))

private lemma erdos99_sav_props {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (E : Finset (Fin n × Fin n))
    (cutT : ℕ → ℝ) (slist : ℕ → List (Fin n × Fin n))
    (hx_strict : StrictMono (fun i : Fin n => sx c (p i)))
    (hE_lt : ∀ e ∈ E, e.1 < e.2)
    (hE_tri : ∀ a b d : Fin n, (a, b) ∈ E → (b, d) ∈ E → (a, d) ∉ E)
    (hvertex_not_on : ∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → hgt c p e (sx c (p k)) ≠ sy (p k))
    (hedges_not_cross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t : ℝ,
      sx c (p e₁.1) < t → t < sx c (p e₁.2) → sx c (p e₂.1) < t → t < sx c (p e₂.2) →
      hgt c p e₁ t ≠ hgt c p e₂ t)
    (hact_inj : ∀ i : ℕ, Set.InjOn (fun e => hgt c p e (cutT i)) (activeE E i))
    (hslist_spec : ∀ i : ℕ, (slist i).Nodup ∧ (∀ e, e ∈ slist i ↔ e ∈ activeE E i) ∧
      (slist i).Pairwise (fun e₁ e₂ => hgt c p e₁ (cutT i) < hgt c p e₂ (cutT i)))
    (horder_at_cut : ∀ (i : ℕ) (k : Fin n) (e₁ e₂ : Fin n × Fin n),
      e₁ ∈ activeE E i → e₂ ∈ activeE E i → e₁.1 ≤ k → k ≤ e₁.2 → e₂.1 ≤ k → k ≤ e₂.2 →
      hgt c p e₁ (sx c (p k)) < hgt c p e₂ (sx c (p k)) →
      hgt c p e₁ (cutT i) < hgt c p e₂ (cutT i))
    (k : Fin n) :
    0 ≤ savE E slist k ∧
    (SidekE c p E 1 k = ∅ → SidekE c p E (-1) k = ∅ → (LkE E k = ∅ ∨ RkE E k = ∅) → 3 ≤ savE E slist k) ∧
    ((SidekE c p E 1 k = ∅ ∨ SidekE c p E (-1) k = ∅) → 1 ≤ savE E slist k) ∧
    ((SidekE c p E 1 k = ∅ ∨ SidekE c p E (-1) k = ∅) → (LkE E k = ∅ ∨ RkE E k = ∅) → 2 ≤ savE E slist k) ∧
    (SidekE c p E 1 k = ∅ → SidekE c p E (-1) k = ∅ → 2 ≤ savE E slist k) := by
  have hSide_inj : ∀ sgn : ℝ, Set.InjOn (fun e => hgt c p e (sx c (p k))) (SidekE c p E sgn k) :=
    fun sgn e₁ he₁ e₂ he₂ heq => by
      by_contra hne
      obtain ⟨hE₁, h1a, h1b, _⟩ := Finset.mem_filter.mp he₁
      obtain ⟨hE₂, h2a, h2b, _⟩ := Finset.mem_filter.mp he₂
      exact hedges_not_cross e₁ hE₁ e₂ hE₂ hne (sx c (p k))
        (hx_strict h1a) (hx_strict h1b) (hx_strict h2a) (hx_strict h2b) heq
  have hLk_sub : LkE E k ⊆ activeE E k.val := fun e he => by
    obtain ⟨hE, h2⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, by rw [← h2]; exact hE_lt e hE, by rw [h2]⟩
  have hRk_sub : RkE E k ⊆ activeE E (k.val + 1) := fun e he => by
    obtain ⟨hE, h1⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, by rw [h1]; exact Nat.lt_succ_self _,
      by rw [← h1]; exact hE_lt e hE⟩
  have hSide_subL : ∀ sgn : ℝ, SidekE c p E sgn k ⊆ activeE E k.val := fun sgn e he => by
    obtain ⟨hE, h1, h2, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, h1, le_of_lt h2⟩
  have hSide_subR : ∀ sgn : ℝ, SidekE c p E sgn k ⊆ activeE E (k.val + 1) := fun sgn e he => by
    obtain ⟨hE, h1, h2, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hE, Nat.lt_succ_of_lt h1, h2⟩
  obtain ⟨B, _, hBmem, hBpair⟩ := exists_sorted_list (SidekE c p E 1 k) _ (hSide_inj 1)
  obtain ⟨T, _, hTmem, hTpair⟩ := exists_sorted_list (SidekE c p E (-1) k) _ (hSide_inj (-1))
  obtain ⟨L, hLnd, hLmem, hLpair⟩ := exists_sorted_list (LkE E k) _ ((hact_inj k.val).mono hLk_sub)
  obtain ⟨R, hRnd, hRmem, hRpair⟩ :=
    exists_sorted_list (RkE E k) _ ((hact_inj (k.val + 1)).mono hRk_sub)
  have hsplit_eq : ∀ (i : ℕ) (M : List (Fin n × Fin n)) (Mk : Finset (Fin n × Fin n)),
      (∀ e, e ∈ M ↔ e ∈ Mk) → Mk ⊆ activeE E i →
      (∀ e ∈ Mk, e.1 ≤ k ∧ k ≤ e.2 ∧ hgt c p e (sx c (p k)) = sy (p k)) →
      (∀ e ∈ activeE E i, e ∈ SidekE c p E 1 k ∨ e ∈ Mk ∨ e ∈ SidekE c p E (-1) k) →
      SidekE c p E 1 k ⊆ activeE E i → SidekE c p E (-1) k ⊆ activeE E i →
      M.Pairwise (fun e₁ e₂ => hgt c p e₁ (cutT i) < hgt c p e₂ (cutT i)) →
      slist i = B ++ M ++ T := by
    intro i M Mk hMmem hMk_sub hM_hgt hcov hBsub hTsub hMpair
    refine sorted_list_unique ?_ (hslist_spec i).2.2 ?_
    · intro e
      rw [(hslist_spec i).2.1, List.mem_append, List.mem_append, hBmem, hMmem, hTmem]
      constructor
      · intro he
        rcases hcov e he with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro h
        rcases h with (h | h) | h
        · exact hBsub h
        · exact hMk_sub h
        · exact hTsub h
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨?_, hMpair, ?_⟩, ?_, ?_⟩
      · exact hBpair.imp_of_mem fun ha hb hr => by
          have ha' := Finset.mem_filter.mp ((hBmem _).mp ha)
          have hb' := Finset.mem_filter.mp ((hBmem _).mp hb)
          exact horder_at_cut i k _ _ (hBsub ((hBmem _).mp ha)) (hBsub ((hBmem _).mp hb))
            ha'.2.1.le ha'.2.2.1.le hb'.2.1.le hb'.2.2.1.le hr
      · intro b hb m hm
        have hb' := Finset.mem_filter.mp ((hBmem b).mp hb)
        have hm' := hM_hgt m ((hMmem m).mp hm)
        exact horder_at_cut i k b m (hBsub ((hBmem b).mp hb)) (hMk_sub ((hMmem m).mp hm))
          hb'.2.1.le hb'.2.2.1.le hm'.1 hm'.2.1 (by rw [hm'.2.2]; linarith [hb'.2.2.2])
      · exact hTpair.imp_of_mem fun ha hb hr => by
          have ha' := Finset.mem_filter.mp ((hTmem _).mp ha)
          have hb' := Finset.mem_filter.mp ((hTmem _).mp hb)
          exact horder_at_cut i k _ _ (hTsub ((hTmem _).mp ha)) (hTsub ((hTmem _).mp hb))
            ha'.2.1.le ha'.2.2.1.le hb'.2.1.le hb'.2.2.1.le hr
      · intro u hu t ht
        have ht' := Finset.mem_filter.mp ((hTmem t).mp ht)
        rcases List.mem_append.mp hu with hb | hm
        · have hb' := Finset.mem_filter.mp ((hBmem u).mp hb)
          exact horder_at_cut i k u t (hBsub ((hBmem u).mp hb)) (hTsub ((hTmem t).mp ht))
            hb'.2.1.le hb'.2.2.1.le ht'.2.1.le ht'.2.2.1.le (by linarith [hb'.2.2.2, ht'.2.2.2])
        · have hm' := hM_hgt u ((hMmem u).mp hm)
          exact horder_at_cut i k u t (hMk_sub ((hMmem u).mp hm)) (hTsub ((hTmem t).mp ht))
            hm'.1 hm'.2.1 ht'.2.1.le ht'.2.2.1.le (by rw [hm'.2.2]; linarith [ht'.2.2.2])
  have hlistL : slist k.val = B ++ L ++ T := by
    refine hsplit_eq k.val L (LkE E k) hLmem hLk_sub ?_ ?_ (hSide_subL 1) (hSide_subL (-1)) hLpair
    · intro e he; obtain ⟨hE, h2⟩ := Finset.mem_filter.mp he
      have hdx : sx c (p e.2) - sx c (p e.1) ≠ 0 := ne_of_gt (sub_pos.mpr (hx_strict (hE_lt e hE)))
      exact ⟨h2 ▸ (hE_lt e hE).le, h2.ge, by rw [← h2]; exact congrArg sy (segPt_right c p hdx)⟩
    · intro e he; obtain ⟨hE, h1, h2⟩ := Finset.mem_filter.mp he
      rcases eq_or_lt_of_le (show k ≤ e.2 from h2) with hk | hk
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hE, hk.symm⟩))
      · rcases lt_or_gt_of_ne (hvertex_not_on e hE k h1 hk) with hlt | hgt'
        · exact Or.inl (Finset.mem_filter.mpr ⟨hE, h1, hk, by linarith⟩)
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hE, h1, hk, by linarith⟩))
  have hlistR : slist (k.val + 1) = B ++ R ++ T := by
    refine hsplit_eq (k.val + 1) R (RkE E k) hRmem hRk_sub ?_ ?_
      (hSide_subR 1) (hSide_subR (-1)) hRpair
    · intro e he; obtain ⟨hE, h1⟩ := Finset.mem_filter.mp he
      exact ⟨h1.le, h1 ▸ (hE_lt e hE).le, by rw [← h1]; exact congrArg sy (segPt_left c p e)⟩
    · intro e he; obtain ⟨hE, h1, h2⟩ := Finset.mem_filter.mp he
      rcases eq_or_lt_of_le (show e.1 ≤ k from Nat.le_of_lt_succ h1) with hk | hk
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hE, hk⟩))
      · rcases lt_or_gt_of_ne (hvertex_not_on e hE k hk h2) with hlt | hgt'
        · exact Or.inl (Finset.mem_filter.mpr ⟨hE, hk, h2, by linarith⟩)
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hE, hk, h2, by linarith⟩))
  have hnil_iff : ∀ {Xs : List (Fin n × Fin n)} {Sk : Finset (Fin n × Fin n)},
      (∀ e, e ∈ Xs ↔ e ∈ Sk) → (Xs = [] ↔ Sk = ∅) := fun hmem => by
    rw [List.eq_nil_iff_forall_not_mem, Finset.eq_empty_iff_forall_notMem]
    exact forall_congr' fun e => not_congr (hmem e)
  have hvs := vertex_savings_of_cost (B := B) (L := L) (R := R) (T := T)
    (c := phi E (B ++ R ++ T) - phi E (B ++ L ++ T) + (L.length : ℤ) + (R.length : ℤ))
    (by
      have hvc := vertex_cost_le hE_lt hE_tri B L R T hLnd
        (fun e he => Finset.mem_filter.mp ((hLmem e).mp he))
        (fun e he => (Finset.mem_filter.mp ((hRmem e).mp he)).2)
      cases L <;> cases R <;> exact hvc)
  rw [hnil_iff hBmem, hnil_iff hTmem, hnil_iff hLmem, hnil_iff hRmem] at hvs
  have hsav_eq : savE E slist k =
      4 - (phi E (B ++ R ++ T) - phi E (B ++ L ++ T) + (L.length : ℤ) + (R.length : ℤ)) := by
    dsimp only [savE]
    rw [hlistL, hlistR, length_eq_card_of_mem hLnd hLmem, length_eq_card_of_mem hRnd hRmem]
  rwa [← hsav_eq] at hvs

private lemma erdos99_side_reach {n : ℕ} (c : ℝ) (p : Fin n → ℝ²) (E : Finset (Fin n × Fin n))
    (cutT : ℕ → ℝ)
    (hx_strict : StrictMono (fun i : Fin n => sx c (p i)))
    (hE_lt : ∀ e ∈ E, e.1 < e.2)
    (hvertex_not_on : ∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → hgt c p e (sx c (p k)) ≠ sy (p k))
    (hedges_not_cross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t : ℝ,
      sx c (p e₁.1) < t → t < sx c (p e₁.2) → sx c (p e₂.1) < t → t < sx c (p e₂.2) →
      hgt c p e₁ t ≠ hgt c p e₂ t)
    (hno_sign_change : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t₁ t₂ : ℝ,
      sx c (p e₁.1) ≤ t₁ → t₁ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₁ → t₁ ≤ sx c (p e₂.2) →
      sx c (p e₁.1) ≤ t₂ → t₂ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₂ → t₂ ≤ sx c (p e₂.2) →
      hgt c p e₁ t₁ < hgt c p e₂ t₁ → hgt c p e₂ t₂ < hgt c p e₁ t₂ → False)
    (hcut_between : ∀ (i : ℕ) (e : Fin n × Fin n), e ∈ activeE E i →
      sx c (p e.1) < cutT i ∧ cutT i < sx c (p e.2))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (a b : Fin n)
    (hab : (a, b) ∈ E) (hSa : SidekE c p E sgn a = ∅)
    (hmin : ∀ f ∈ RkE E a, sgn * hgt c p (a, b) (cutT (a.val + 1)) ≤ sgn * hgt c p f (cutT (a.val + 1))) :
    (∃ j : Fin n, a < j ∧ j < b ∧ SidekE c p E sgn j = ∅ ∧ LkE E j = ∅) ∨ SidekE c p E sgn b = ∅ := by
  have hno_cross_sgn : ∀ (e₁ e₂ : Fin n × Fin n) (t₁ t₂ : ℝ),
      e₁ ∈ E → e₂ ∈ E → e₁ ≠ e₂ →
      sx c (p e₁.1) ≤ t₁ → t₁ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₁ → t₁ ≤ sx c (p e₂.2) →
      sx c (p e₁.1) ≤ t₂ → t₂ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₂ → t₂ ≤ sx c (p e₂.2) →
      sgn * hgt c p e₁ t₁ < sgn * hgt c p e₂ t₁ →
      sgn * hgt c p e₂ t₂ < sgn * hgt c p e₁ t₂ → False := by
    intro e₁ e₂ t₁ t₂ he₁ he₂ hne a1 b1 c1 d1 a2 b2 c2 d2 h1 h2
    rcases hsgn with rfl | rfl
    · exact hno_sign_change e₁ he₁ e₂ he₂ hne t₁ t₂ a1 b1 c1 d1 a2 b2 c2 d2
        (by linarith) (by linarith)
    · exact hno_sign_change e₂ he₂ e₁ he₁ hne.symm t₁ t₂ c1 d1 a1 b1 c2 d2 a2 b2
        (by linarith) (by linarith)
  have hno_side : ∀ (w : Fin n), a < w → w ≤ b →
      (∀ u : Fin n, a < u → u < w → sgn * hgt c p (a, b) (sx c (p u)) < sgn * sy (p u)) →
      ∀ f ∈ E, f.1 < w → w ≤ f.2 →
        ¬ (sgn * hgt c p f (sx c (p w)) < sgn * hgt c p (a, b) (sx c (p w))) := by
    intro w haw hwb hclr f hf hfw hwf hlt
    have hne : (a, b) ≠ f := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rcases lt_trichotomy f.1 a with hu | hu | hu
    · have hnotS : f ∉ SidekE c p E sgn a := by rw [hSa]; exact Finset.notMem_empty f
      have hlt_a : sgn * hgt c p (a, b) (sx c (p a)) < sgn * hgt c p f (sx c (p a)) := by
        rw [show hgt c p (a, b) (sx c (p a)) = sy (p a) from congrArg sy (segPt_left c p (a, b))]
        have hle : sgn * sy (p a) ≤ sgn * hgt c p f (sx c (p a)) :=
          le_of_not_gt fun h => hnotS (Finset.mem_filter.mpr ⟨hf, hu, lt_of_lt_of_le haw hwf, h⟩)
        have hne_a := hvertex_not_on f hf a hu (lt_of_lt_of_le haw hwf)
        exact lt_of_le_of_ne hle fun h => hne_a (by rcases hsgn with rfl | rfl <;> linarith)
      exact hno_cross_sgn (a, b) f (sx c (p a)) (sx c (p w)) hab hf hne
        le_rfl (hx_strict (hE_lt _ hab)).le (hx_strict hu).le
        (hx_strict (lt_of_lt_of_le haw hwf)).le (hx_strict haw).le (hx_strict.monotone hwb)
        (hx_strict hfw).le (hx_strict.monotone hwf) hlt_a hlt
    · have hact1 : (a, b) ∈ activeE E (a.val + 1) :=
        Finset.mem_filter.mpr ⟨hab, Nat.lt_succ_self _, hE_lt _ hab⟩
      have hact2 : f ∈ activeE E (a.val + 1) :=
        Finset.mem_filter.mpr ⟨hf, by rw [hu]; exact Nat.lt_succ_self _,
          by rw [← hu]; exact hE_lt f hf⟩
      have hc1 := hcut_between (a.val + 1) (a, b) hact1; have hc2 := hcut_between (a.val + 1) f hact2
      have hneq_c := hedges_not_cross (a, b) hab f hf hne (cutT (a.val + 1)) hc1.1 hc1.2 hc2.1 hc2.2
      have hlt_c : sgn * hgt c p (a, b) (cutT (a.val + 1)) < sgn * hgt c p f (cutT (a.val + 1)) :=
        lt_of_le_of_ne (hmin f (Finset.mem_filter.mpr ⟨hf, hu⟩))
          fun h => hneq_c (by rcases hsgn with rfl | rfl <;> linarith)
      exact hno_cross_sgn (a, b) f (cutT (a.val + 1)) (sx c (p w)) hab hf hne
        hc1.1.le hc1.2.le hc2.1.le hc2.2.le (hx_strict haw).le (hx_strict.monotone hwb)
        (hx_strict hfw).le (hx_strict.monotone hwf) hlt_c hlt
    · have hlt_u : sgn * hgt c p (a, b) (sx c (p f.1)) < sgn * hgt c p f (sx c (p f.1)) := by
        rw [show hgt c p f (sx c (p f.1)) = sy (p f.1) from congrArg sy (segPt_left c p f)]
        exact hclr f.1 hu hfw
      exact hno_cross_sgn (a, b) f (sx c (p f.1)) (sx c (p w)) hab hf hne
        (hx_strict hu).le (hx_strict (lt_of_lt_of_le hfw hwb)).le
        le_rfl (hx_strict (hE_lt f hf)).le (hx_strict haw).le (hx_strict.monotone hwb)
        (hx_strict hfw).le (hx_strict.monotone hwf) hlt_u hlt
  let S := Finset.univ.filter (fun j : Fin n =>
    a < j ∧ j < b ∧ sgn * sy (p j) < sgn * hgt c p (a, b) (sx c (p j)))
  by_cases hS : S.Nonempty
  · left
    let j := S.min' hS
    obtain ⟨_, haj, hjb, hjy⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hclr : ∀ u : Fin n, a < u → u < j → sgn * hgt c p (a, b) (sx c (p u)) < sgn * sy (p u) := by
      intro u hau huj
      have huS : u ∉ S := fun hu => not_le_of_gt huj (Finset.min'_le S u hu)
      have hle : sgn * hgt c p (a, b) (sx c (p u)) ≤ sgn * sy (p u) := le_of_not_gt fun h =>
        huS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hau, lt_trans huj hjb, h⟩)
      have hne_u := hvertex_not_on (a, b) hab u hau (lt_trans huj hjb)
      exact lt_of_le_of_ne hle fun h => hne_u (by rcases hsgn with rfl | rfl <;> linarith)
    refine ⟨j, haj, hjb, Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_⟩
    · obtain ⟨hE, h1, h2, hlt⟩ := Finset.mem_filter.mp hf
      exact hno_side j haj hjb.le hclr f hE h1 h2.le (lt_trans hlt hjy)
    · obtain ⟨hE, h2⟩ := Finset.mem_filter.mp hf
      have hdx : sx c (p f.2) - sx c (p f.1) ≠ 0 := ne_of_gt (sub_pos.mpr (hx_strict (hE_lt f hE)))
      have hfy : hgt c p f (sx c (p j)) = sy (p j) := by
        rw [← h2]; exact congrArg sy (segPt_right c p hdx)
      exact hno_side j haj hjb.le hclr f hE (h2 ▸ hE_lt f hE) h2.ge (by rw [hfy]; exact hjy)
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hclr : ∀ u : Fin n, a < u → u < b → sgn * hgt c p (a, b) (sx c (p u)) < sgn * sy (p u) := by
      intro u hau hub
      have hle : sgn * hgt c p (a, b) (sx c (p u)) ≤ sgn * sy (p u) := le_of_not_gt fun h => by
        have : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hau, hub, h⟩
        rw [hS] at this; exact Finset.notMem_empty u this
      have hne_u := hvertex_not_on (a, b) hab u hau hub
      exact lt_of_le_of_ne hle fun h => hne_u (by rcases hsgn with rfl | rfl <;> linarith)
    refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
    obtain ⟨hE, h1, h2, hlt⟩ := Finset.mem_filter.mp hf
    have hdx : sx c (p b) - sx c (p a) ≠ 0 := ne_of_gt (sub_pos.mpr (hx_strict (hE_lt _ hab)))
    have hby : hgt c p (a, b) (sx c (p b)) = sy (p b) := congrArg sy (segPt_right c p hdx)
    exact hno_side b (hE_lt _ hab) le_rfl hclr f hE h1 h2.le (by rw [hby]; exact hlt)

private lemma erdos99_sum_sav_ge_eight {n : ℕ} (hn : 3 ≤ n)
    (c : ℝ) (p : Fin n → ℝ²) (E : Finset (Fin n × Fin n))
    (cutT : ℕ → ℝ) (slist : ℕ → List (Fin n × Fin n))
    (hE_lt : ∀ e ∈ E, e.1 < e.2)
    (hE_tri : ∀ a b d : Fin n, (a, b) ∈ E → (b, d) ∈ E → (a, d) ∉ E)
    (hvertex_not_on : ∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → hgt c p e (sx c (p k)) ≠ sy (p k))
    (hact_inj : ∀ i : ℕ, Set.InjOn (fun e => hgt c p e (cutT i)) (activeE E i))
    (hsav_props : ∀ k : Fin n,
      0 ≤ savE E slist k ∧
      (SidekE c p E 1 k = ∅ → SidekE c p E (-1) k = ∅ → (LkE E k = ∅ ∨ RkE E k = ∅) → 3 ≤ savE E slist k) ∧
      ((SidekE c p E 1 k = ∅ ∨ SidekE c p E (-1) k = ∅) → 1 ≤ savE E slist k) ∧
      ((SidekE c p E 1 k = ∅ ∨ SidekE c p E (-1) k = ∅) → (LkE E k = ∅ ∨ RkE E k = ∅) → 2 ≤ savE E slist k) ∧
      (SidekE c p E 1 k = ∅ → SidekE c p E (-1) k = ∅ → 2 ≤ savE E slist k))
    (hside_reach : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ (a b : Fin n),
      (a, b) ∈ E → SidekE c p E sgn a = ∅ →
      (∀ f ∈ RkE E a, sgn * hgt c p (a, b) (cutT (a.val + 1)) ≤ sgn * hgt c p f (cutT (a.val + 1))) →
      (∃ j : Fin n, a < j ∧ j < b ∧ SidekE c p E sgn j = ∅ ∧ LkE E j = ∅) ∨ SidekE c p E sgn b = ∅) :
    8 ≤ ∑ k : Fin n, savE E slist k := by
  by_contra hlt8; push Not at hlt8
  let k0 : Fin n := ⟨0, by omega⟩; let k1 : Fin n := ⟨1, by omega⟩
  let klast : Fin n := ⟨n - 1, by omega⟩
  have hk0_last : k0 ≠ klast := fun h => by
    have hv := congrArg Fin.val h; dsimp only [k0, klast] at hv; omega
  have hk1_0 : k1 ≠ k0 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [k1, k0] at hv; omega
  have hk1_last : k1 ≠ klast := fun h => by
    have hv := congrArg Fin.val h; dsimp only [k1, klast] at hv; omega
  have hSide0 : ∀ sgn : ℝ, SidekE c p E sgn k0 = ∅ := fun sgn =>
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => Nat.not_lt_zero _ (Finset.mem_filter.mp he).2.1
  have hLk0 : LkE E k0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
    obtain ⟨hE, h2⟩ := Finset.mem_filter.mp he
    have := hE_lt e hE; rw [h2] at this; exact Nat.not_lt_zero _ this
  have hSidel : ∀ sgn : ℝ, SidekE c p E sgn klast = ∅ := fun sgn =>
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      have h1 : klast.val < e.2.val := (Finset.mem_filter.mp he).2.2.1
      have h2 := e.2.isLt; dsimp only [klast] at h1; omega
  have hRkl : RkE E klast = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
    obtain ⟨hE, h1⟩ := Finset.mem_filter.mp he
    have hlt : e.1.val < e.2.val := hE_lt e hE; have h2 := e.2.isLt
    rw [h1] at hlt; dsimp only [klast] at hlt; omega
  have hs0 : 3 ≤ savE E slist k0 := (hsav_props k0).2.1 (hSide0 1) (hSide0 (-1)) (Or.inl hLk0)
  have hsl : 3 ≤ savE E slist klast := (hsav_props klast).2.1 (hSidel 1) (hSidel (-1)) (Or.inr hRkl)
  have hmid1 : ∀ j : Fin n, j ≠ k0 → j ≠ klast → savE E slist j ≤ 1 := fun j hj0 hjl => by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k0, klast, j} : Finset (Fin n)))
      (fun i _ _ => (hsav_props i).1)
    rw [Finset.sum_insert (by simp [hk0_last, hj0.symm]),
      Finset.sum_insert (by simp [hjl.symm]), Finset.sum_singleton] at hle; omega
  have hmid2 : ∀ j₁ j₂ : Fin n, j₁ ≠ k0 → j₁ ≠ klast → j₂ ≠ k0 → j₂ ≠ klast → j₁ ≠ j₂ →
      savE E slist j₁ + savE E slist j₂ ≤ 1 := fun j₁ j₂ h10 h1l h20 h2l h12 => by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({k0, klast, j₁, j₂} : Finset (Fin n))) (fun i _ _ => (hsav_props i).1)
    rw [Finset.sum_insert (by simp [hk0_last, h10.symm, h20.symm]),
      Finset.sum_insert (by simp [h1l.symm, h2l.symm]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at hle; omega
  have hSor : ∀ {sgn : ℝ} {j : Fin n}, (sgn = 1 ∨ sgn = -1) → SidekE c p E sgn j = ∅ →
      SidekE c p E 1 j = ∅ ∨ SidekE c p E (-1) j = ∅ := by
    rintro sgn j (rfl | rfl) hS
    · exact Or.inl hS
    · exact Or.inr hS
  have hRk0_ne : (RkE E k0).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hne0 : ∀ e ∈ E, e.1 ≠ k0 := fun e hE h1 => by
      have : e ∈ RkE E k0 := Finset.mem_filter.mpr ⟨hE, h1⟩
      rw [hempty] at this; exact Finset.notMem_empty e this
    have hS1 : SidekE c p E 1 k1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      obtain ⟨hE, h1, _, _⟩ := Finset.mem_filter.mp he; have h1' : e.1.val < k1.val := h1
      exact hne0 e hE (Fin.ext (by dsimp only [k1, k0] at h1' ⊢; omega))
    have hLk1 : LkE E k1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      obtain ⟨hE, h2⟩ := Finset.mem_filter.mp he
      have hlt : e.1.val < e.2.val := hE_lt e hE; rw [h2] at hlt
      exact hne0 e hE (Fin.ext (by dsimp only [k1, k0] at hlt ⊢; omega))
    have hge := (hsav_props k1).2.2.2.1 (Or.inl hS1) (Or.inl hLk1)
    have hle := hmid1 k1 hk1_0 hk1_last; omega
  have hstep_side : ∀ (sgn : ℝ) (a b : Fin n), (sgn = 1 ∨ sgn = -1) →
      (a, b) ∈ E → SidekE c p E sgn a = ∅ →
      (∀ f ∈ RkE E a, sgn * hgt c p (a, b) (cutT (a.val + 1)) ≤ sgn * hgt c p f (cutT (a.val + 1))) →
      SidekE c p E sgn b = ∅ := fun sgn a b hsgn hab hSa hmin => by
    rcases hside_reach sgn hsgn a b hab hSa hmin with ⟨j, haj, hjb, hSj, hLj⟩ | hSb
    · exfalso
      have hj0 : j ≠ k0 := fun h => by
        have haj' : a.val < j.val := haj; rw [h] at haj'; dsimp only [k0] at haj'; omega
      have hjl : j ≠ klast := fun h => by
        have hjb' : j.val < b.val := hjb; have hb := b.isLt
        rw [h] at hjb'; dsimp only [klast] at hjb'; omega
      have hge := (hsav_props j).2.2.2.1 (hSor hsgn hSj) (Or.inl hLj)
      have hle := hmid1 j hj0 hjl; omega
    · exact hSb
  have hchain_contra : ∀ (sgn : ℝ) (v : Fin n), (sgn = 1 ∨ sgn = -1) →
      (k0, v) ∈ E → (k0, klast) ∈ E → v ≠ klast → SidekE c p E sgn v = ∅ → False :=
    fun sgn v hsgn hv hkl hvl hSv => by
      have hv0 : v ≠ k0 := ne_of_gt (hE_lt _ hv)
      have hsv : 1 ≤ savE E slist v := (hsav_props v).2.2.1 (hSor hsgn hSv)
      have hRv_ne : (RkE E v).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hge := (hsav_props v).2.2.2.1 (hSor hsgn hSv) (Or.inr hempty)
        have hle := hmid1 v hv0 hvl; omega
      obtain ⟨e2, he2_mem, he2_min⟩ :=
        Finset.exists_min_image (RkE E v) (fun e => sgn * hgt c p e (cutT (v.val + 1))) hRv_ne
      obtain ⟨he2E, he21⟩ := Finset.mem_filter.mp he2_mem
      have he2_eq : (v, e2.2) = e2 := Prod.ext he21.symm rfl
      have he2E' : (v, e2.2) ∈ E := by rw [he2_eq]; exact he2E
      have hSv2 : SidekE c p E sgn e2.2 = ∅ :=
        hstep_side sgn v e2.2 hsgn he2E' hSv (fun f hf => by rw [he2_eq]; exact he2_min f hf)
      by_cases hv2l : e2.2 = klast
      · exact hE_tri k0 v klast hv (by rw [← hv2l]; exact he2E') hkl
      · have hv20 : e2.2 ≠ k0 := ne_of_gt (lt_trans (hE_lt _ hv) (hE_lt _ he2E'))
        have hsv2 : 1 ≤ savE E slist e2.2 := (hsav_props e2.2).2.2.1 (hSor hsgn hSv2)
        have := hmid2 v e2.2 hv0 hvl hv20 hv2l (ne_of_lt (hE_lt _ he2E')); omega
  obtain ⟨eb, heb_mem, heb_min⟩ :=
    Finset.exists_min_image (RkE E k0) (fun e => (1 : ℝ) * hgt c p e (cutT (k0.val + 1))) hRk0_ne
  obtain ⟨et, het_mem, het_min⟩ :=
    Finset.exists_min_image (RkE E k0) (fun e => (-1 : ℝ) * hgt c p e (cutT (k0.val + 1))) hRk0_ne
  obtain ⟨hebE, heb1⟩ := Finset.mem_filter.mp heb_mem
  obtain ⟨hetE, het1⟩ := Finset.mem_filter.mp het_mem
  have heb_eq : (k0, eb.2) = eb := Prod.ext heb1.symm rfl
  have het_eq : (k0, et.2) = et := Prod.ext het1.symm rfl
  have hebE' : (k0, eb.2) ∈ E := by rw [heb_eq]; exact hebE
  have hetE' : (k0, et.2) ∈ E := by rw [het_eq]; exact hetE
  have hBb : SidekE c p E 1 eb.2 = ∅ :=
    hstep_side 1 k0 eb.2 (Or.inl rfl) hebE' (hSide0 1) (fun f hf => by rw [heb_eq]; exact heb_min f hf)
  have hTt : SidekE c p E (-1) et.2 = ∅ :=
    hstep_side (-1) k0 et.2 (Or.inr rfl) hetE' (hSide0 (-1))
      (fun f hf => by rw [het_eq]; exact het_min f hf)
  by_cases hbl : eb.2 = klast
  · by_cases htl : et.2 = klast
    · have hkl_mem : (k0, klast) ∈ E := by rw [← hbl]; exact hebE'
      have hR_uniq : ∀ f ∈ RkE E k0, f = (k0, klast) := fun f hf => by
        have h1 : hgt c p (k0, klast) (cutT (k0.val + 1)) ≤ hgt c p f (cutT (k0.val + 1)) := by
          have hle : (1 : ℝ) * hgt c p eb (cutT (k0.val + 1)) ≤ (1 : ℝ) * hgt c p f (cutT (k0.val + 1)) :=
            heb_min f hf
          rw [← heb_eq, hbl] at hle; linarith
        have h2 : hgt c p f (cutT (k0.val + 1)) ≤ hgt c p (k0, klast) (cutT (k0.val + 1)) := by
          have hle : (-1 : ℝ) * hgt c p et (cutT (k0.val + 1)) ≤ (-1 : ℝ) * hgt c p f (cutT (k0.val + 1)) :=
            het_min f hf
          rw [← het_eq, htl] at hle; linarith
        have hact1 : f ∈ activeE E (k0.val + 1) := by
          obtain ⟨hE, h1'⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨hE, by rw [h1']; exact Nat.lt_succ_self _,
            by rw [← h1']; exact hE_lt f hE⟩
        have hact2 : (k0, klast) ∈ activeE E (k0.val + 1) :=
          Finset.mem_filter.mpr ⟨hkl_mem, Nat.lt_succ_self _, by dsimp only [k0, klast]; omega⟩
        exact hact_inj (k0.val + 1) hact1 hact2 (le_antisymm h2 h1)
      have hLk1 : LkE E k1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
        obtain ⟨hE, h2⟩ := Finset.mem_filter.mp hf
        have hlt : f.1.val < f.2.val := hE_lt f hE; rw [h2] at hlt
        have hf1 : f.1 = k0 := Fin.ext (by dsimp only [k1, k0] at hlt ⊢; omega)
        exact hk1_last (h2.symm.trans (congrArg Prod.snd (hR_uniq f (Finset.mem_filter.mpr ⟨hE, hf1⟩))))
      have hne_on := hvertex_not_on (k0, klast) hkl_mem k1
        (show k0.val < k1.val by dsimp only [k0, k1]; omega)
        (show k1.val < klast.val by dsimp only [k1, klast]; omega)
      have h2 : 2 ≤ savE E slist k1 := by
        rcases lt_or_gt_of_ne hne_on with hlt | hgt'
        · refine (hsav_props k1).2.2.2.1 (Or.inr (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_))
            (Or.inl hLk1)
          obtain ⟨hE, h1, _, hfy⟩ := Finset.mem_filter.mp hf; have h1' : f.1.val < k1.val := h1
          rw [hR_uniq f (Finset.mem_filter.mpr ⟨hE, Fin.ext (by dsimp only [k1, k0] at h1' ⊢; omega)⟩)]
            at hfy; linarith
        · refine (hsav_props k1).2.2.2.1 (Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_))
            (Or.inl hLk1)
          obtain ⟨hE, h1, _, hfy⟩ := Finset.mem_filter.mp hf; have h1' : f.1.val < k1.val := h1
          rw [hR_uniq f (Finset.mem_filter.mpr ⟨hE, Fin.ext (by dsimp only [k1, k0] at h1' ⊢; omega)⟩)]
            at hfy; linarith
      have := hmid1 k1 hk1_0 hk1_last; omega
    · exact hchain_contra (-1) et.2 (Or.inr rfl) hetE' (by rw [← hbl]; exact hebE') htl hTt
  · by_cases htl : et.2 = klast
    · exact hchain_contra 1 eb.2 (Or.inl rfl) hebE' (by rw [← htl]; exact hetE') hbl hBb
    · have hb0 : eb.2 ≠ k0 := ne_of_gt (hE_lt _ hebE')
      have ht0 : et.2 ≠ k0 := ne_of_gt (hE_lt _ hetE')
      by_cases hbt : eb.2 = et.2
      · have hge := (hsav_props eb.2).2.2.2.2 hBb (by rw [hbt]; exact hTt)
        have hle := hmid1 eb.2 hb0 hbl; omega
      · have hsb := (hsav_props eb.2).2.2.1 (Or.inl hBb)
        have hst := (hsav_props et.2).2.2.1 (Or.inr hTt)
        have hle := hmid2 eb.2 et.2 hb0 hbl ht0 htl hbt; omega

private lemma erdos99_card_eq {n : ℕ} (A : Finset ℝ²) (p : Fin n → ℝ²)
    (hp_mem : ∀ i : Fin n, p i ∈ A) (hp_inj : Function.Injective p)
    (hp_surj : ∀ q ∈ A, ∃ i : Fin n, p i = q)
    (E : Finset (Fin n × Fin n))
    (hE_lt : ∀ e ∈ E, e.1 < e.2)
    (hE_dist : ∀ e ∈ E, dist (p e.1) (p e.2) = 1)
    (hE_mem : ∀ u v : Fin n, u < v → dist (p u) (p v) = 1 → (u, v) ∈ E) :
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card = 2 * E.card := by
  let S₁ : Finset (ℝ² × ℝ²) := E.image (fun e => (p e.1, p e.2))
  let S₂ : Finset (ℝ² × ℝ²) := E.image (fun e => (p e.2, p e.1))
  have hcard₁ : S₁.card = E.card := Finset.card_image_of_injOn fun e₁ _ e₂ _ h => by
    have h' := Prod.mk.inj h
    exact Prod.ext (hp_inj h'.1) (hp_inj h'.2)
  have hcard₂ : S₂.card = E.card := Finset.card_image_of_injOn fun e₁ _ e₂ _ h => by
    have h' := Prod.mk.inj h
    exact Prod.ext (hp_inj h'.2) (hp_inj h'.1)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨e₂, he₂, hEq⟩ := Finset.mem_image.mp hz₂
    have h' := Prod.mk.inj hEq
    have h1 := hp_inj h'.1
    have h2 := hp_inj h'.2
    have hlt₁ := hE_lt e₁ he₁
    have hlt₂ := hE_lt e₂ he₂
    rw [← h1, ← h2] at hlt₁
    exact lt_irrefl _ (lt_trans hlt₂ hlt₁)
  have hEqSet : (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1) = S₁ ∪ S₂ := by
    ext ⟨q₁, q₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image, S₁, S₂]
    constructor
    · rintro ⟨⟨hq₁, hq₂⟩, hd⟩
      obtain ⟨u, rfl⟩ := hp_surj q₁ hq₁
      obtain ⟨v, rfl⟩ := hp_surj q₂ hq₂
      have huv : u ≠ v := fun h => by rw [h, dist_self] at hd; norm_num at hd
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · exact Or.inl ⟨(u, v), hE_mem u v hlt hd, rfl⟩
      · exact Or.inr ⟨(v, u), hE_mem v u hlt (by rw [dist_comm]; exact hd), rfl⟩
    · rintro (⟨e, he, hEq⟩ | ⟨e, he, hEq⟩)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨hp_mem e.1, hp_mem e.2⟩, hE_dist e he⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨hp_mem e.2, hp_mem e.1⟩, by rw [dist_comm]; exact hE_dist e he⟩
  rw [hEqSet, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂, two_mul]

private lemma erdos99_geom_props {n : ℕ} (A : Finset ℝ²)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b)
    (htri : ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, dist a b = 1 ∧ dist b d = 1 ∧ dist a d = 1)
    (c : ℝ) (p : Fin n → ℝ²) (E : Finset (Fin n × Fin n))
    (hp_mem : ∀ i : Fin n, p i ∈ A)
    (hx_strict : StrictMono (fun i : Fin n => sx c (p i)))
    (hp_inj : Function.Injective p)
    (hE_lt : ∀ e ∈ E, e.1 < e.2)
    (hE_dist : ∀ e ∈ E, dist (p e.1) (p e.2) = 1) :
    (∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → hgt c p e (sx c (p k)) ≠ sy (p k)) ∧
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t : ℝ,
      sx c (p e₁.1) < t → t < sx c (p e₁.2) → sx c (p e₂.1) < t → t < sx c (p e₂.2) →
      hgt c p e₁ t ≠ hgt c p e₂ t) ∧
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t₁ t₂ : ℝ,
      sx c (p e₁.1) ≤ t₁ → t₁ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₁ → t₁ ≤ sx c (p e₂.2) →
      sx c (p e₁.1) ≤ t₂ → t₂ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₂ → t₂ ≤ sx c (p e₂.2) →
      hgt c p e₁ t₁ < hgt c p e₂ t₁ → hgt c p e₂ t₂ < hgt c p e₁ t₂ → False) := by
  have hvertex_not_on : ∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → hgt c p e (sx c (p k)) ≠ sy (p k) := by
    intro e he k h1 h2 heq
    have hdx : 0 < sx c (p e.2) - sx c (p e.1) := sub_pos.mpr (hx_strict (hE_lt e he))
    have hpt : segPt c p e (sx c (p k)) = p k := eq_of_xy_eq c (x_segPt c p hdx.ne' (sx c (p k))) heq
    have hadd := OMA.R_Erdos99_erdos_99_R3.dist_add_dist_of_mem_segment
      (hpt ▸ segPt_mem_segment c p (hx_strict h1).le (hx_strict h2).le hdx)
    have d1 : 1 ≤ dist (p e.1) (p k) := hsep _ (hp_mem e.1) _ (hp_mem k) (fun h => ne_of_lt h1 (hp_inj h))
    have d2 : 1 ≤ dist (p k) (p e.2) := hsep _ (hp_mem k) _ (hp_mem e.2) (fun h => ne_of_lt h2 (hp_inj h))
    rw [hE_dist e he] at hadd; linarith
  have hedges_not_cross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t : ℝ,
      sx c (p e₁.1) < t → t < sx c (p e₁.2) → sx c (p e₂.1) < t → t < sx c (p e₂.2) →
      hgt c p e₁ t ≠ hgt c p e₂ t := by
    intro e₁ he₁ e₂ he₂ hne t ha₁ hb₁ ha₂ hb₂ heq
    have hdx₁ : 0 < sx c (p e₁.2) - sx c (p e₁.1) := sub_pos.mpr (hx_strict (hE_lt e₁ he₁))
    have hdx₂ : 0 < sx c (p e₂.2) - sx c (p e₂.1) := sub_pos.mpr (hx_strict (hE_lt e₂ he₂))
    have hz_eq : segPt c p e₁ t = segPt c p e₂ t :=
      eq_of_xy_eq c ((x_segPt c p hdx₁.ne' t).trans (x_segPt c p hdx₂.ne' t).symm) heq
    have hn₁ : ‖p e₁.2 - p e₁.1‖ = 1 := by rw [← dist_eq_norm, dist_comm, hE_dist e₁ he₁]
    have hn₂ : ‖p e₂.2 - p e₂.1‖ = 1 := by rw [← dist_eq_norm, dist_comm, hE_dist e₂ he₂]
    by_cases h1 : e₁.1 = e₂.1
    · have h2 : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext h1 h)
      let r₁ := (t - sx c (p e₁.1)) / (sx c (p e₁.2) - sx c (p e₁.1))
      let r₂ := (t - sx c (p e₂.1)) / (sx c (p e₂.2) - sx c (p e₂.1))
      have hvec : r₁ • (p e₁.2 - p e₁.1) = r₂ • (p e₂.2 - p e₂.1) := by
        have hs₁ : segPt c p e₁ t - p e₁.1 = r₁ • (p e₁.2 - p e₁.1) := by
          dsimp only [segPt, r₁, sx]; rw [sub_smul, one_smul, smul_sub]; abel
        have hs₂ : segPt c p e₂ t - p e₂.1 = r₂ • (p e₂.2 - p e₂.1) := by
          dsimp only [segPt, r₂, sx]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [← hs₁, ← hs₂, hz_eq, h1]
      have hv := unit_ray_unique (div_pos (sub_pos.mpr ha₁) hdx₁) (div_pos (sub_pos.mpr ha₂) hdx₂)
        hn₁ hn₂ hvec
      rw [h1] at hv; exact h2 (hp_inj (sub_left_inj.mp hv))
    · by_cases h2 : e₁.2 = e₂.2
      · let r₁ := (t - sx c (p e₁.1)) / (sx c (p e₁.2) - sx c (p e₁.1))
        let r₂ := (t - sx c (p e₂.1)) / (sx c (p e₂.2) - sx c (p e₂.1))
        have hvec : (1 - r₁) • (p e₁.2 - p e₁.1) = (1 - r₂) • (p e₂.2 - p e₂.1) := by
          have hs₁ : p e₁.2 - segPt c p e₁ t = (1 - r₁) • (p e₁.2 - p e₁.1) := by
            dsimp only [segPt, r₁, sx]; simp only [smul_sub, sub_smul, one_smul]; abel
          have hs₂ : p e₂.2 - segPt c p e₂ t = (1 - r₂) • (p e₂.2 - p e₂.1) := by
            dsimp only [segPt, r₂, sx]; simp only [smul_sub, sub_smul, one_smul]; abel
          rw [← hs₁, ← hs₂, hz_eq, h2]
        have hv := unit_ray_unique (sub_pos.mpr ((div_lt_one hdx₁).mpr (by linarith)))
          (sub_pos.mpr ((div_lt_one hdx₂).mpr (by linarith))) hn₁ hn₂ hvec
        rw [h2] at hv; exact h1 (hp_inj (sub_right_inj.mp hv))
      · have hdisj := OMA.R_Erdos99_erdos_99_R3.unit_segments_disjoint A hsep htri
          (hp_mem e₁.1) (fun _ => hp_mem e₁.2) (hp_mem e₁.2) (hp_mem e₂.1) (hp_mem e₂.2)
          (hE_dist e₁ he₁) (hE_dist e₂ he₂) (fun h => h1 (hp_inj h))
          (fun h => by have := congrArg (sx c) h; linarith) (fun h => by have := congrArg (sx c) h; linarith)
          (fun h => h2 (hp_inj h))
        exact Set.disjoint_left.mp hdisj
          (segPt_mem_segment c p ha₁.le hb₁.le hdx₁)
          (by rw [hz_eq]; exact segPt_mem_segment c p ha₂.le hb₂.le hdx₂)
  have hno_sign_change : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ t₁ t₂ : ℝ,
      sx c (p e₁.1) ≤ t₁ → t₁ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₁ → t₁ ≤ sx c (p e₂.2) →
      sx c (p e₁.1) ≤ t₂ → t₂ ≤ sx c (p e₁.2) → sx c (p e₂.1) ≤ t₂ → t₂ ≤ sx c (p e₂.2) →
      hgt c p e₁ t₁ < hgt c p e₂ t₁ → hgt c p e₂ t₂ < hgt c p e₁ t₂ → False := by
    intro e₁ he₁ e₂ he₂ hne t₁ t₂ ha₁ hb₁ hc₁ hd₁ ha₂ hb₂ hc₂ hd₂ hlt₁ hlt₂
    have htne : t₁ ≠ t₂ := fun h => by rw [h] at hlt₁; linarith
    let d₁ := hgt c p e₂ t₁ - hgt c p e₁ t₁
    let d₂ := hgt c p e₁ t₂ - hgt c p e₂ t₂
    have hsum_pos : 0 < d₁ + d₂ := add_pos (sub_pos.mpr hlt₁) (sub_pos.mpr hlt₂)
    let α := d₁ / (d₁ + d₂)
    have hα0 : 0 < α := div_pos (sub_pos.mpr hlt₁) hsum_pos
    have hα1 : α < 1 := (div_lt_one hsum_pos).mpr (lt_add_of_pos_right d₁ (sub_pos.mpr hlt₂))
    let tm := (1 - α) * t₁ + α * t₂
    have hlo : min t₁ t₂ < tm := by
      rcases lt_or_gt_of_ne htne with h | h
      · rw [min_eq_left h.le]; dsimp only [tm]; nlinarith
      · rw [min_eq_right h.le]; dsimp only [tm]; nlinarith
    have hhi : tm < max t₁ t₂ := by
      rcases lt_or_gt_of_ne htne with h | h
      · rw [max_eq_right h.le]; dsimp only [tm]; nlinarith
      · rw [max_eq_left h.le]; dsimp only [tm]; nlinarith
    have heqm : hgt c p e₁ tm = hgt c p e₂ tm := by
      dsimp only [tm]; rw [hgt_affine, hgt_affine]
      have hmul : α * (d₁ + d₂) = d₁ := div_mul_cancel₀ d₁ hsum_pos.ne'
      dsimp only [d₁, d₂] at hmul; linear_combination hmul
    exact hedges_not_cross e₁ he₁ e₂ he₂ hne tm
      (lt_of_le_of_lt (le_min ha₁ ha₂) hlo) (lt_of_lt_of_le hhi (max_le hb₁ hb₂))
      (lt_of_le_of_lt (le_min hc₁ hc₂) hlo) (lt_of_lt_of_le hhi (max_le hd₁ hd₂)) heqm
  exact ⟨hvertex_not_on, hedges_not_cross, hno_sign_change⟩

private lemma erdos99_sum_sav_eq {n : ℕ} (E : Finset (Fin n × Fin n))
    (slist : ℕ → List (Fin n × Fin n))
    (hslist_zero : slist 0 = []) (hslist_n : slist n = []) :
    ∑ k : Fin n, savE E slist k = 4 * (n : ℤ) - 2 * (E.card : ℤ) := by
  have htel : ∑ k : Fin n, (phi E (slist (k.val + 1)) - phi E (slist k.val)) = 0 := by
    rw [← Finset.sum_range (fun i => phi E (slist (i + 1)) - phi E (slist i)),
      Finset.sum_range_sub (fun i => phi E (slist i)), hslist_n, hslist_zero, sub_self]
  have hsumL : (∑ k : Fin n, ((LkE E k).card : ℤ)) = (E.card : ℤ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise
      (f := fun e : Fin n × Fin n => e.2) (s := E) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hsumR : (∑ k : Fin n, ((RkE E k).card : ℤ)) = (E.card : ℤ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise
      (f := fun e : Fin n × Fin n => e.1) (s := E) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hexp : ∑ k : Fin n, savE E slist k = (∑ _ : Fin n, (4 : ℤ)) -
      ((∑ k : Fin n, (phi E (slist (k.val + 1)) - phi E (slist k.val))) +
        (∑ k : Fin n, ((LkE E k).card : ℤ)) + (∑ k : Fin n, ((RkE E k).card : ℤ))) := by
    simp only [savE, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    htel, hsumL, hsumR]; ring

private lemma erdos99_sweep_bound {n : ℕ} (hn : 3 ≤ n) (A : Finset ℝ²)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b)
    (htri : ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, dist a b = 1 ∧ dist b d = 1 ∧ dist a d = 1)
    (c : ℝ) (p : Fin n → ℝ²) (E : Finset (Fin n × Fin n))
    (hp_mem : ∀ i : Fin n, p i ∈ A)
    (hx_strict : StrictMono (fun i : Fin n => sx c (p i)))
    (hp_inj : Function.Injective p)
    (hE_lt : ∀ e ∈ E, e.1 < e.2)
    (hE_dist : ∀ e ∈ E, dist (p e.1) (p e.2) = 1) :
    2 * E.card ≤ 4 * n - 8 := by
  have hE_tri : ∀ a b d : Fin n, (a, b) ∈ E → (b, d) ∈ E → (a, d) ∉ E := fun a b d hab hbd had =>
    htri ⟨p a, hp_mem a, p b, hp_mem b, p d, hp_mem d,
      hE_dist (a, b) hab, hE_dist (b, d) hbd, hE_dist (a, d) had⟩
  obtain ⟨hvertex_not_on, hedges_not_cross, hno_sign_change⟩ :=
    erdos99_geom_props A hsep htri c p E hp_mem hx_strict hp_inj hE_lt hE_dist
  let cutT (i : ℕ) : ℝ :=
    if h : 1 ≤ i ∧ i < n then (sx c (p ⟨i - 1, by omega⟩) + sx c (p ⟨i, h.2⟩)) / 2 else 0
  have hcut_between : ∀ (i : ℕ) (e : Fin n × Fin n), e ∈ activeE E i →
      sx c (p e.1) < cutT i ∧ cutT i < sx c (p e.2) := by
    intro i e he
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
    have hi : 1 ≤ i ∧ i < n := ⟨by omega, lt_of_le_of_lt h2 e.2.isLt⟩
    have hle1 : sx c (p e.1) ≤ sx c (p ⟨i - 1, by omega⟩) :=
      hx_strict.monotone (show e.1 ≤ ⟨i - 1, by omega⟩ by simp [Fin.le_def]; omega)
    have hle2 : sx c (p ⟨i, hi.2⟩) ≤ sx c (p e.2) :=
      hx_strict.monotone (show ⟨i, hi.2⟩ ≤ e.2 by simp [Fin.le_def]; omega)
    have hgap : sx c (p ⟨i - 1, by omega⟩) < sx c (p ⟨i, hi.2⟩) :=
      hx_strict (show (⟨i - 1, by omega⟩ : Fin n) < ⟨i, hi.2⟩ by simp [Fin.lt_def]; omega)
    dsimp only [cutT]; rw [dif_pos hi]; exact ⟨by linarith, by linarith⟩
  have hact_inj : ∀ i : ℕ, Set.InjOn (fun e => hgt c p e (cutT i)) (activeE E i) := fun i e₁ he₁ e₂ he₂ heq => by
    by_contra hne
    have hb₁ := hcut_between i e₁ he₁; have hb₂ := hcut_between i e₂ he₂
    exact hedges_not_cross e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
      hne (cutT i) hb₁.1 hb₁.2 hb₂.1 hb₂.2 heq
  let slist (i : ℕ) : List (Fin n × Fin n) :=
    Classical.choose (exists_sorted_list (activeE E i) (fun e => hgt c p e (cutT i)) (hact_inj i))
  have hslist_spec : ∀ i : ℕ, (slist i).Nodup ∧ (∀ e, e ∈ slist i ↔ e ∈ activeE E i) ∧
      (slist i).Pairwise (fun e₁ e₂ => hgt c p e₁ (cutT i) < hgt c p e₂ (cutT i)) := fun i =>
    Classical.choose_spec (exists_sorted_list (activeE E i) (fun e => hgt c p e (cutT i)) (hact_inj i))
  have hslist_zero : slist 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
    have := (Finset.mem_filter.mp ((hslist_spec 0).2.1 e |>.mp he)).2.1; omega
  have hslist_n : slist n = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
    have := (Finset.mem_filter.mp ((hslist_spec n).2.1 e |>.mp he)).2.2; omega
  have horder_at_cut : ∀ (i : ℕ) (k : Fin n) (e₁ e₂ : Fin n × Fin n),
      e₁ ∈ activeE E i → e₂ ∈ activeE E i → e₁.1 ≤ k → k ≤ e₁.2 → e₂.1 ≤ k → k ≤ e₂.2 →
      hgt c p e₁ (sx c (p k)) < hgt c p e₂ (sx c (p k)) →
      hgt c p e₁ (cutT i) < hgt c p e₂ (cutT i) := by
    intro i k e₁ e₂ ha₁ ha₂ h1l h1r h2l h2r hlt
    have hne : e₁ ≠ e₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hc₁ := hcut_between i e₁ ha₁; have hc₂ := hcut_between i e₂ ha₂
    have he₁ := (Finset.mem_filter.mp ha₁).1; have he₂ := (Finset.mem_filter.mp ha₂).1
    refine lt_of_le_of_ne (le_of_not_gt fun hgt' =>
      hno_sign_change e₁ he₁ e₂ he₂ hne (sx c (p k)) (cutT i)
        (hx_strict.monotone h1l) (hx_strict.monotone h1r)
        (hx_strict.monotone h2l) (hx_strict.monotone h2r)
        hc₁.1.le hc₁.2.le hc₂.1.le hc₂.2.le hlt hgt')
      (hedges_not_cross e₁ he₁ e₂ he₂ hne (cutT i) hc₁.1 hc₁.2 hc₂.1 hc₂.2)
  have hsav_props := erdos99_sav_props c p E cutT slist hx_strict hE_lt hE_tri hvertex_not_on
    hedges_not_cross hact_inj hslist_spec horder_at_cut
  have hsum_sav := erdos99_sum_sav_eq E slist hslist_zero hslist_n
  have hside_reach := erdos99_side_reach c p E cutT hx_strict hE_lt hvertex_not_on
    hedges_not_cross hno_sign_change hcut_between
  have h8 : 8 ≤ ∑ k : Fin n, savE E slist k :=
    erdos99_sum_sav_ge_eight hn c p E cutT slist hE_lt hE_tri hvertex_not_on hact_inj
      hsav_props hside_reach
  have hle : 2 * (E.card : ℤ) ≤ 4 * (n : ℤ) - 8 := by linarith
  omega

theorem ordered_unit_edges_le : OMA.R_Erdos99_erdos_99_R3.H1 := by
  intro n hn A hAcard hsep htri
  obtain ⟨c, hc_inj⟩ := exists_injective_shear A
  let xs : Finset ℝ := A.image (sx c)
  have hxs_card : xs.card = n := by rw [Finset.card_image_of_injOn hc_inj, hAcard]
  let ordIso : Fin n ≃o xs := xs.orderIsoOfFin hxs_card
  let p : Fin n → ℝ² := fun i => Classical.choose (Finset.mem_image.mp (ordIso i).2)
  have hp_spec : ∀ i : Fin n, p i ∈ A ∧ sx c (p i) = (ordIso i : ℝ) := fun i =>
    Classical.choose_spec (Finset.mem_image.mp (ordIso i).2)
  have hp_mem : ∀ i : Fin n, p i ∈ A := fun i => (hp_spec i).1
  have hx_strict : StrictMono (fun i : Fin n => sx c (p i)) := fun i j hij => by
    dsimp only
    rw [(hp_spec i).2, (hp_spec j).2]; exact ordIso.strictMono hij
  have hp_inj : Function.Injective p := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ne_of_lt (hx_strict hlt) (congrArg (sx c) hij)
    · exact ne_of_gt (hx_strict hlt) (congrArg (sx c) hij)
  have hp_surj : ∀ q ∈ A, ∃ i : Fin n, p i = q := fun q hq => by
    let i := ordIso.symm ⟨sx c q, Finset.mem_image_of_mem (sx c) hq⟩
    refine ⟨i, hc_inj (hp_mem i) hq ?_⟩
    change sx c (p i) = sx c q
    rw [(hp_spec i).2]
    exact congrArg Subtype.val (ordIso.apply_symm_apply ⟨sx c q, Finset.mem_image_of_mem (sx c) hq⟩)
  let E : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1 < e.2 ∧ dist (p e.1) (p e.2) = 1)
  have hE_lt : ∀ e ∈ E, e.1 < e.2 := fun e he => (Finset.mem_filter.mp he).2.1
  have hE_dist : ∀ e ∈ E, dist (p e.1) (p e.2) = 1 := fun e he => (Finset.mem_filter.mp he).2.2
  have hE_mem : ∀ u v : Fin n, u < v → dist (p u) (p v) = 1 → (u, v) ∈ E := fun u v hlt hd =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hd⟩
  rw [erdos99_card_eq A p hp_mem hp_inj hp_surj E hE_lt hE_dist hE_mem]
  exact erdos99_sweep_bound hn A hsep htri c p E hp_mem hx_strict hp_inj hE_lt hE_dist

end OMA.Erdos99Euler

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3.H1 :=
  OMA.Erdos99Euler.ordered_unit_edges_le
