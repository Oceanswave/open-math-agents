import OMAStatements.S_mo_157736
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-157736`: Expected maximum of independent Rademacher walks

We prove all three parts of the theorem for the expected maximum `M k t` of `k` independent
`t`-step simple symmetric random walks:
1. **Exact two-walk formula**: Using `max x y = (x + y + |x - y|) / 2`, sign-flip symmetry, and
   concatenation of two `t`-step walks into a `2t`-step walk, we get
   `M 2 t = avg (fun w => |score w|) / 2`. Grouping by the number `j` of `+1` steps gives
   `∑ w, |score w| = 2 ∑_{j < t} 2 (t - j) C(2t, j)`, which telescopes via
   `(j + 1) C(2t, j + 1) = (2t - j) C(2t, j)` to `2 t C(2t, t)`, yielding
   `M 2 t = t * centralBinom t / 4 ^ t` and hence `√t / 2 ≤ M 2 t`.
2. **Three-walk identity**: The identity
   `max x (max y z) + max (-x) (max (-y) (-z)) = max x y + max y z + max z x - (x + y + z)`
   together with sign-flip symmetry gives `M 3 t = (3 / 2) * M 2 t ≥ (3 / 4) * √t`.
3. **Sub-multiplicative / super-additive round composition**: Indexing `k * l` walks of length
   `s + t` by `(i, j) : Fin k × Fin l`, swapping within each block `j` to place the best first-stage
   walk at coordinate `i = 0`, and choosing the best second-stage walk among `(0, j)` yields
   `M k s + M l t ≤ M (k * l) (s + t)`.
4. **Upper bound**: `score w ≤ t` gives `M k t ≤ t`, while Jensen's inequality for `exp`
   (from `x + 1 ≤ exp x`) and the exact MGF `avg (exp (λ * score)) = cosh(λ)^t ≤ exp(t λ^2 / 2)`
   at `λ = √(2 log k / t)` give `M k t ≤ √(2 t log k)`.
5. **Lower bound**: Iterating the round composition inequality with `2`-walk and `3`-walk blocks
   (splitting on `k = 1, 2, 3`, `k ≥ 3^t`, `2^t ≤ k < 3^t`, and `4 ≤ k < 2^t` via `m = Nat.log 2 k`
   and `t = m * q + r`) yields `min (√(t log k) / 2) (√2 / 2 * t) ≤ M k t`, which specializes to
   `√(t log k) / 2 ≤ M k t` whenever `log k ≤ 2 t`.
-/

open OMA.S_mo_157736.RademacherRounds

private lemma avg_congr_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

private lemma avg_congr {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x = g x) : avg f = avg g := by
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun x _ => h x

private lemma avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private lemma avg_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private lemma avg_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

private lemma avg_div_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    avg (fun x => f x / c) = avg f / c := by
  unfold avg
  rw [← Finset.sum_div]
  ring

private lemma avg_const {Ω : Type*} [Fintype Ω] (hΩ : Nonempty Ω) (c : ℝ) :
    avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Ω : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Fintype.card_pos_iff.mpr hΩ))
  exact mul_div_cancel_left₀ c hne

private lemma avg_le_avg {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private lemma avg_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ × Ω₂ → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

private lemma avg_prod_right {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ × Ω₂ → ℝ) :
    avg f = avg (fun y => avg (fun x => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

private lemma avg_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (h₂ : Nonempty Ω₂) (f : Ω₁ → ℝ) :
    avg (fun p : Ω₁ × Ω₂ => f p.1) = avg f := by
  rw [avg_prod]
  exact avg_congr fun x => avg_const h₂ (f x)

private lemma avg_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (h₁ : Nonempty Ω₁) (f : Ω₂ → ℝ) :
    avg (fun p : Ω₁ × Ω₂ => f p.2) = avg f := by
  rw [avg_prod_right]
  exact avg_congr fun y => avg_const h₁ (f y)

private lemma avg_mul_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    avg (fun p : Ω₁ × Ω₂ => f p.1 * g p.2) = avg f * avg g := by
  rw [avg_prod]
  have h1 : (fun x => avg (fun y => f x * g y)) = fun x => f x * avg g :=
    funext fun x => avg_const_mul (f x) g
  rw [h1]
  have h2 : (fun x => f x * avg g) = fun x => avg g * f x := funext fun x => mul_comm _ _
  rw [h2, avg_const_mul, mul_comm]

private lemma avg_pi_coord {α : Type*} {n : ℕ} [Fintype α]
    (hα : Nonempty α) (hn : 0 < n) (j : Fin n) (f : α → ℝ) :
    avg (fun u : Fin n → α => f (u j)) = avg f := by
  have hn_eq : n = 1 + (n - 1) := by omega
  let j0 : Fin n := ⟨0, hn⟩
  let σ : Fin n ≃ Fin (1 + (n - 1)) := (Equiv.swap j0 j).trans (finCongr hn_eq)
  have hσj : σ j = Fin.castAdd (n - 1) 0 := by
    apply Fin.ext
    simp [σ, j0]
  let e : (Fin n → α) ≃ α × (Fin (n - 1) → α) :=
    { toFun := fun u => (u j, fun k => u (σ.symm (Fin.natAdd 1 k)))
      invFun := fun p i => match finSumFinEquiv.symm (σ i) with
        | Sum.inl _ => p.1
        | Sum.inr k => p.2 k
      left_inv := fun u => funext fun i => by
        dsimp only
        rcases h : finSumFinEquiv.symm (σ i) with z | k
        · have hz : z = 0 := Fin.eq_zero z
          subst hz
          have hi : σ i = σ j := by
            rw [hσj]
            simpa using congrArg finSumFinEquiv h
          dsimp only
          rw [σ.injective hi]
        · have hi : σ i = Fin.natAdd 1 k := by
            simpa using congrArg finSumFinEquiv h
          have hi' : σ.symm (Fin.natAdd 1 k) = i := by
            rw [← hi, Equiv.symm_apply_apply]
          dsimp only
          rw [hi']
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [hσj, finSumFinEquiv_symm_apply_castAdd])
        (funext fun k => by
          dsimp only
          rw [Equiv.apply_symm_apply, finSumFinEquiv_symm_apply_natAdd]) }
  have hne : Nonempty (Fin (n - 1) → α) := hα.elim fun a => ⟨fun _ => a⟩
  rw [← avg_congr_equiv e.symm (fun u : Fin n → α => f (u j))]
  have hfun : (fun p : α × (Fin (n - 1) → α) => f (e.symm p j)) = fun p => f p.1 :=
    funext fun p => by
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rw [hσj, finSumFinEquiv_symm_apply_castAdd]
  rw [hfun]
  exact avg_fst hne f

private lemma le_best {I : Type*} [Fintype I] (f : I → ℝ) (i : I) : f i ≤ best f := by
  have hne : (Finset.univ : Finset I).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [best, dif_pos hne]
  exact Finset.le_sup' f (Finset.mem_univ i)

private lemma best_le {I : Type*} [Fintype I] {f : I → ℝ} {c : ℝ}
    (hI : Nonempty I) (h : ∀ i, f i ≤ c) : best f ≤ c := by
  obtain ⟨i0⟩ := hI
  have hne : (Finset.univ : Finset I).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  rw [best, dif_pos hne]
  exact Finset.sup'_le hne _ fun i _ => h i

private lemma exists_eq_best {I : Type*} [Fintype I] (hI : Nonempty I) (f : I → ℝ) :
    ∃ i, best f = f i := by
  obtain ⟨i0⟩ := hI
  have hne : (Finset.univ : Finset I).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  rw [best, dif_pos hne]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne f
  exact ⟨i, hi⟩

private lemma best_congr_equiv {I J : Type*} [Fintype I] [Fintype J]
    (hI : Nonempty I) (hJ : Nonempty J) (e : I ≃ J) (f : J → ℝ) :
    best (fun i => f (e i)) = best f := by
  refine le_antisymm (best_le hI fun i => le_best f (e i)) (best_le hJ fun j => ?_)
  have h := le_best (fun i => f (e i)) (e.symm j)
  simpa only [Equiv.apply_symm_apply] using h

private lemma best_fin_one (f : Fin 1 → ℝ) : best f = f 0 :=
  le_antisymm (best_le ⟨0⟩ fun i => by rw [Fin.eq_zero i]) (le_best f 0)

private lemma best_fin_two (f : Fin 2 → ℝ) : best f = max (f 0) (f 1) := by
  refine le_antisymm (best_le ⟨0⟩ fun i => ?_) (max_le (le_best f 0) (le_best f 1))
  rcases i with ⟨_ | _ | n, hn⟩
  · exact le_max_left (f 0) (f 1)
  · exact le_max_right (f 0) (f 1)
  · omega

private lemma best_fin_three (f : Fin 3 → ℝ) : best f = max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm (best_le ⟨0⟩ fun i => ?_)
    (max_le (le_best f 0) (max_le (le_best f 1) (le_best f 2)))
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · omega

private lemma score_not {t : ℕ} (w : Fin t → Bool) :
    score (fun i => !(w i)) = -score w := by
  unfold score
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i <;> simp [h]

private lemma score_le {t : ℕ} (w : Fin t → Bool) : score w ≤ (t : ℝ) := by
  unfold score
  calc ∑ i : Fin t, (if w i then (1 : ℝ) else -1)
      ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ => by cases w i <;> norm_num
    _ = (t : ℝ) := by simp

private lemma avg_score_eq_zero (t : ℕ) :
    avg (fun w : Fin t → Bool => score w) = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun w i => !(w i)
      invFun := fun w i => !(w i)
      left_inv := fun w => funext fun i => Bool.not_not (w i)
      right_inv := fun w => funext fun i => Bool.not_not (w i) }
  have h1 : avg (fun w : Fin t → Bool => score w) = avg (fun w : Fin t → Bool => -score w) := by
    rw [← avg_congr_equiv e (fun w : Fin t → Bool => score w)]
    exact avg_congr fun w => score_not w
  have h2 : avg (fun w : Fin t → Bool => -score w) = -avg (fun w : Fin t → Bool => score w) := by
    have hneg : (fun w : Fin t → Bool => -score w) = fun w => (-1 : ℝ) * score w :=
      funext fun w => by ring
    rw [hneg, avg_const_mul]
    ring
  linarith

private lemma M_one (t : ℕ) : M 1 t = 0 := by
  rw [M]
  let e : (Fin 1 → Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun a => a 0
      invFun := fun w _ => w
      left_inv := fun a => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  have h1 : avg (fun a : Fin 1 → Fin t → Bool => best (fun i => score (a i))) =
      avg (fun a : Fin 1 → Fin t → Bool => score (e a)) :=
    avg_congr fun a => best_fin_one (fun i => score (a i))
  rw [h1, avg_congr_equiv e (fun w => score w), avg_score_eq_zero]

private lemma M_mono_k {k₁ k₂ t : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) :
    M k₁ t ≤ M k₂ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  let e : (Fin (k₁ + d) → Fin t → Bool) ≃
      (Fin k₁ → Fin t → Bool) × (Fin d → Fin t → Bool) :=
    { toFun := fun c => (fun i => c (Fin.castAdd d i), fun j => c (Fin.natAdd k₁ j))
      invFun := fun p idx => Sum.elim p.1 p.2 (finSumFinEquiv.symm idx)
      left_inv := fun c => funext fun idx => by
        dsimp only
        rcases h : finSumFinEquiv.symm idx with i | j
        · have hi : idx = Fin.castAdd d i := by simpa using congrArg finSumFinEquiv h
          simp only [Sum.elim_inl, ← hi]
        · have hj : idx = Fin.natAdd k₁ j := by simpa using congrArg finSumFinEquiv h
          simp only [Sum.elim_inr, ← hj]
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl])
        (funext fun j => by simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]) }
  calc M k₁ t
      = avg (fun p : (Fin k₁ → Fin t → Bool) × (Fin d → Fin t → Bool) =>
          best (fun i => score (p.1 i))) :=
        (avg_fst (Ω₂ := Fin d → Fin t → Bool) ⟨fun _ _ => false⟩ _).symm
    _ ≤ avg (fun p : (Fin k₁ → Fin t → Bool) × (Fin d → Fin t → Bool) =>
          best (fun idx => score (e.symm p idx))) := by
        refine avg_le_avg fun p => best_le ⟨⟨0, hk₁⟩⟩ fun i => ?_
        have h := le_best (fun idx : Fin (k₁ + d) => score (e.symm p idx)) (Fin.castAdd d i)
        have hval : e.symm p (Fin.castAdd d i) = p.1 i := by
          dsimp only [e, Equiv.coe_fn_symm_mk]
          rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
        rwa [hval] at h
    _ = M (k₁ + d) t := by
        rw [M]
        exact avg_congr_equiv e.symm (fun a => best (fun idx => score (a idx)))

private lemma M_two_eq_avg_max (t : ℕ) :
    M 2 t = avg (fun p : (Fin t → Bool) × (Fin t → Bool) => max (score p.1) (score p.2)) := by
  let e : (Fin 2 → Fin t → Bool) ≃ (Fin t → Bool) × (Fin t → Bool) :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
      left_inv := fun a => funext fun i => by
        rcases i with ⟨_ | _ | n, hn⟩
        · rfl
        · rfl
        · omega
      right_inv := fun _ => rfl }
  rw [M, ← avg_congr_equiv e.symm]
  exact avg_congr fun p => best_fin_two (fun i => score (e.symm p i))

private lemma M_two_eq_half_avg_abs (t : ℕ) :
    M 2 t = avg (fun w : Fin (2 * t) → Bool => |score w|) / 2 := by
  rw [M_two_eq_avg_max]
  have hmax : ∀ x y : ℝ, max x y = (x + y + |x - y|) / 2 := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have h1 : avg (fun p : (Fin t → Bool) × (Fin t → Bool) => max (score p.1) (score p.2)) =
      avg (fun p : (Fin t → Bool) × (Fin t → Bool) => |score p.1 - score p.2|) / 2 := by
    rw [avg_congr (fun p : (Fin t → Bool) × (Fin t → Bool) => hmax (score p.1) (score p.2)),
      avg_div_const, avg_add, avg_add,
      avg_fst ⟨fun _ => false⟩ (fun w => score w), avg_snd ⟨fun _ => false⟩ (fun w => score w),
      avg_score_eq_zero, zero_add, zero_add]
  rw [h1]
  congr 1
  let eflip : (Fin t → Bool) × (Fin t → Bool) ≃ (Fin t → Bool) × (Fin t → Bool) :=
    { toFun := fun p => (p.1, fun i => !(p.2 i))
      invFun := fun p => (p.1, fun i => !(p.2 i))
      left_inv := fun ⟨_, v⟩ => Prod.ext rfl (funext fun i => Bool.not_not (v i))
      right_inv := fun ⟨_, v⟩ => Prod.ext rfl (funext fun i => Bool.not_not (v i)) }
  let ecat : (Fin t → Bool) × (Fin t → Bool) ≃ (Fin (2 * t) → Bool) :=
    { toFun := fun p idx => Sum.elim p.1 p.2 (finSumFinEquiv.symm (finCongr (two_mul t) idx))
      invFun := fun w =>
        (fun i => w ((finCongr (two_mul t)).symm (Fin.castAdd t i)),
         fun j => w ((finCongr (two_mul t)).symm (Fin.natAdd t j)))
      left_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun i => by
          dsimp only
          simp only [Equiv.apply_symm_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl])
        (funext fun j => by
          dsimp only
          simp only [Equiv.apply_symm_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr])
      right_inv := fun w => funext fun idx => by
        dsimp only
        rcases h : finSumFinEquiv.symm (finCongr (two_mul t) idx) with i | j
        · have hi : finCongr (two_mul t) idx = Fin.castAdd t i := by
            simpa using congrArg finSumFinEquiv h
          simp only [Sum.elim_inl, ← hi, Equiv.symm_apply_apply]
        · have hj : finCongr (two_mul t) idx = Fin.natAdd t j := by
            simpa using congrArg finSumFinEquiv h
          simp only [Sum.elim_inr, ← hj, Equiv.symm_apply_apply] }
  rw [← avg_congr_equiv eflip, ← avg_congr_equiv ecat]
  refine avg_congr fun p => ?_
  dsimp only [eflip, Equiv.coe_fn_mk]
  rw [score_not, sub_neg_eq_add]
  congr 1
  symm
  unfold score
  rw [Fintype.sum_equiv (finCongr (two_mul t))
    (fun idx => if ecat p idx then (1 : ℝ) else -1)
    (fun idx' => if Sum.elim p.1 p.2 (finSumFinEquiv.symm idx') then (1 : ℝ) else -1)
    (fun _ => rfl)]
  rw [Fin.sum_univ_add]
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.elim_inl, Sum.elim_inr]

private lemma score_eq_cnt {n : ℕ} (w : Fin n → Bool) :
    score w = 2 * ((Finset.univ.filter (fun i => w i = true)).card : ℝ) - (n : ℝ) := by
  unfold score
  have h1 : ∀ i : Fin n,
      (if w i then (1 : ℝ) else -1) = 2 * (if w i = true then (1 : ℝ) else 0) - 1 := by
    intro i
    cases w i <;> norm_num
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma card_filter_cnt (n j : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool =>
      (Finset.univ.filter (fun i => w i = true)).card = j)).card = n.choose j := by
  have hbij : (Finset.univ.filter (fun w : Fin n → Bool =>
      (Finset.univ.filter (fun i => w i = true)).card = j)).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i => w i = true)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ heq
      funext i
      have hi : (i ∈ Finset.univ.filter (fun k => w₁ k = true)) ↔
          (i ∈ Finset.univ.filter (fun k => w₂ k = true)) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h₁ : w₁ i
      · cases h₂ : w₂ i
        · rfl
        · exfalso
          have h := hi.mpr h₂
          rw [h₁] at h
          exact Bool.false_ne_true h
      · cases h₂ : w₂ i
        · exfalso
          have h := hi.mp h₁
          rw [h₂] at h
          exact Bool.false_ne_true h
        · rfl
    · intro s hs
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hflt : Finset.univ.filter (fun i => decide (i ∈ s) = true) = s := by
          ext i
          simp
        rw [hflt, hcard]
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

private lemma sum_abs_score_two_mul (t : ℕ) :
    ∑ w : Fin (2 * t) → Bool, |score w| = 2 * ((t : ℝ) * (Nat.centralBinom t : ℝ)) := by
  let cnt : (Fin (2 * t) → Bool) → ℕ :=
    fun w => (Finset.univ.filter (fun i : Fin (2 * t) => w i = true)).card
  have hscore : ∀ w : Fin (2 * t) → Bool, |score w| = 2 * |(cnt w : ℝ) - (t : ℝ)| := by
    intro w
    rw [score_eq_cnt w]
    have hmul : 2 * (cnt w : ℝ) - ((2 * t : ℕ) : ℝ) = 2 * ((cnt w : ℝ) - (t : ℝ)) := by
      push_cast
      ring
    rw [hmul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin (2 * t) → Bool)),
      cnt w ∈ Finset.range (2 * t + 1) := by
    intro w _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc cnt w ≤ (Finset.univ : Finset (Fin (2 * t))).card := Finset.card_filter_le _ _
      _ = 2 * t := Finset.card_fin (2 * t)
  have hfib : ∑ w : Fin (2 * t) → Bool, |score w| =
      ∑ j ∈ Finset.range (2 * t + 1),
        ((2 * t).choose j : ℝ) * (2 * |(j : ℝ) - (t : ℝ)|) := by
    simp_rw [hscore]
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun j => 2 * |(j : ℝ) - (t : ℝ)|)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_cnt]
  rw [hfib]
  have hsplit : 2 * t + 1 = (t + 1) + t := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  have hmid : ((2 * t).choose t : ℝ) * (2 * |(t : ℝ) - (t : ℝ)|) = 0 := by simp
  rw [hmid, add_zero]
  have hsym : ∑ k ∈ Finset.range t,
      ((2 * t).choose ((t + 1) + k) : ℝ) * (2 * |(((t + 1) + k : ℕ) : ℝ) - (t : ℝ)|) =
      ∑ j ∈ Finset.range t, ((2 * t).choose j : ℝ) * (2 * |(j : ℝ) - (t : ℝ)|) := by
    rw [← Finset.sum_range_reflect
      (fun k => ((2 * t).choose ((t + 1) + k) : ℝ) * (2 * |(((t + 1) + k : ℕ) : ℝ) - (t : ℝ)|)) t]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < t := Finset.mem_range.mp hj
    have hidx : (t + 1) + (t - 1 - j) = 2 * t - j := by omega
    rw [hidx, Nat.choose_symm (by omega : j ≤ 2 * t)]
    have hcast : ((2 * t - j : ℕ) : ℝ) = 2 * (t : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ 2 * t), Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    have habs : |2 * (t : ℝ) - (j : ℝ) - (t : ℝ)| = |(j : ℝ) - (t : ℝ)| := by
      rw [show 2 * (t : ℝ) - (j : ℝ) - (t : ℝ) = -((j : ℝ) - (t : ℝ)) by ring, abs_neg]
    rw [habs]
  rw [hsym, ← two_mul]
  congr 1
  have htel : ∀ m : ℕ, m ≤ t →
      ∑ j ∈ Finset.range m, ((2 * t).choose j : ℝ) * (2 * |(j : ℝ) - (t : ℝ)|) =
        (m : ℝ) * ((2 * t).choose m : ℝ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      have hmt : (m : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega)
      rw [abs_of_nonpos (by linarith : (m : ℝ) - (t : ℝ) ≤ 0)]
      have hch : (((2 * t).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
          (((2 * t).choose m * (2 * t - m) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (2 * t) m
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : m ≤ 2 * t),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hch
      calc (m : ℝ) * ((2 * t).choose m : ℝ) + ((2 * t).choose m : ℝ) * (2 * -((m : ℝ) - (t : ℝ)))
          = ((2 * t).choose m : ℝ) * (2 * (t : ℝ) - (m : ℝ)) := by ring
        _ = ((2 * t).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := hch.symm
        _ = ((m + 1 : ℕ) : ℝ) * ((2 * t).choose (m + 1) : ℝ) := by push_cast; ring
  rw [htel t le_rfl, Nat.centralBinom_eq_two_mul_choose]

private lemma M_two (t : ℕ) : M 2 t = (t : ℝ) * (Nat.centralBinom t : ℝ) / 4 ^ t := by
  rw [M_two_eq_half_avg_abs]
  unfold avg
  rw [sum_abs_score_two_mul]
  have h4 : 2 ^ (2 * t) = 4 ^ t := by rw [pow_mul]; rfl
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, h4, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma centralBinom_sq_lower : ∀ n : ℕ,
    16 ^ (n + 1) ≤ 4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2
  | 0 => by decide
  | n + 1 => by
    have ih := centralBinom_sq_lower n
    have hrec := Nat.succ_mul_centralBinom_succ (n + 1)
    have hmul : 16 ^ (n + 2) * (n + 2) ≤
        4 * (n + 2) * (Nat.centralBinom (n + 2)) ^ 2 * (n + 2) := by
      calc 16 ^ (n + 2) * (n + 2)
          = 16 * (n + 2) * 16 ^ (n + 1) := by rw [pow_succ]; ring
        _ ≤ 16 * (n + 2) * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 64 * (n + 1) * (n + 2) * (Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ ≤ 16 * (2 * (n + 1) + 1) ^ 2 * (Nat.centralBinom (n + 1)) ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            have hlin : 64 * (n + 1) * (n + 2) + 16 = 16 * (2 * (n + 1) + 1) ^ 2 := by ring
            omega
        _ = 4 * (2 * (2 * (n + 1) + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = 4 * ((n + 2) * Nat.centralBinom (n + 2)) ^ 2 := by rw [← hrec]
        _ = 4 * (n + 2) * (Nat.centralBinom (n + 2)) ^ 2 * (n + 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)

private lemma M_two_lower (t : ℕ) : Real.sqrt (t : ℝ) / 2 ≤ M 2 t := by
  cases t with
  | zero => rw [M_two]; simp
  | succ n =>
    rw [M_two]
    have hnat : ((16 ^ (n + 1) : ℕ) : ℝ) ≤
        ((4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast centralBinom_sq_lower n
    have h16 : ((4 : ℝ) ^ (n + 1)) ^ 2 = ((16 ^ (n + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have h16le : ((4 : ℝ) ^ (n + 1)) ^ 2 ≤
        4 * ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) ^ 2 := by
      rw [h16]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
    have hsq : (Real.sqrt ((n + 1 : ℕ) : ℝ) / 2) ^ 2 ≤
        (((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2) (by positivity)]
      calc ((n + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (n + 1)) ^ 2
          ≤ ((n + 1 : ℕ) : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h16le (Nat.cast_nonneg _)
        _ = (((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ)) ^ 2 * 2 ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq

private lemma three_max_id (x y z : ℝ) :
    max x (max y z) + max (-x) (max (-y) (-z)) =
      max x y + max y z + max z x - (x + y + z) := by
  have hstep : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      max a (max b c) + max (-a) (max (-b) (-c)) =
        max a b + max b c + max c a - (a + b + c) := by
    intro a b c hab hbc
    have hac : a ≤ c := le_trans hab hbc
    rw [max_eq_right hbc, max_eq_right hac,
      max_eq_left (neg_le_neg hbc), max_eq_left (neg_le_neg hab),
      max_eq_right hab, max_eq_left hac]
    ring
  have hswap12 : ∀ a b c : ℝ,
      max a (max b c) + max (-a) (max (-b) (-c)) = max a b + max b c + max c a - (a + b + c) →
      max b (max a c) + max (-b) (max (-a) (-c)) = max b a + max a c + max c b - (b + a + c) := by
    intro a b c h
    rw [max_left_comm b a c, max_left_comm (-b) (-a) (-c), h,
      max_comm b a, max_comm c b, max_comm a c]
    ring
  have hswap23 : ∀ a b c : ℝ,
      max a (max b c) + max (-a) (max (-b) (-c)) = max a b + max b c + max c a - (a + b + c) →
      max a (max c b) + max (-a) (max (-c) (-b)) = max a c + max c b + max b a - (a + c + b) := by
    intro a b c h
    rw [max_comm c b, max_comm (-c) (-b), h, max_comm a c, max_comm b a]
    ring
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hstep x y z hxy hyz
    · rcases le_total x z with hxz | hzx
      · exact hswap23 x z y (hstep x z y hxz hzy)
      · exact hswap23 x z y (hswap12 z x y (hstep z x y hzx hxy))
  · rcases le_total x z with hxz | hzx
    · exact hswap12 y x z (hstep y x z hyx hxz)
    · rcases le_total y z with hyz | hzy
      · exact hswap12 y x z (hswap23 y z x (hstep y z x hyz hzx))
      · exact hswap12 y x z (hswap23 y z x (hswap12 z y x (hstep z y x hzy hyx)))

private lemma M_three_eq (t : ℕ) : M 3 t = (3 / 2 : ℝ) * M 2 t := by
  let e3 : (Fin 3 → Fin t → Bool) ≃
      (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) :=
    { toFun := fun a => (a 0, (a 1, a 2))
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun a => funext fun i => by
        rcases i with ⟨_ | _ | _ | n, hn⟩
        · rfl
        · rfl
        · rfl
        · omega
      right_inv := fun _ => rfl }
  have hM3 : M 3 t = avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
      max (score p.1) (max (score p.2.1) (score p.2.2))) := by
    rw [M, ← avg_congr_equiv e3.symm]
    exact avg_congr fun p => best_fin_three (fun i => score (e3.symm p i))
  let eflip3 : ((Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool))) ≃
      ((Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool))) :=
    { toFun := fun p => (fun i => !(p.1 i), (fun i => !(p.2.1 i), fun i => !(p.2.2 i)))
      invFun := fun p => (fun i => !(p.1 i), (fun i => !(p.2.1 i), fun i => !(p.2.2 i)))
      left_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => Bool.not_not _)
        (Prod.ext (funext fun _ => Bool.not_not _) (funext fun _ => Bool.not_not _))
      right_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => Bool.not_not _)
        (Prod.ext (funext fun _ => Bool.not_not _) (funext fun _ => Bool.not_not _)) }
  have hM3_neg : M 3 t = avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
      max (-score p.1) (max (-score p.2.1) (-score p.2.2))) := by
    rw [hM3, ← avg_congr_equiv eflip3]
    exact avg_congr fun p => by
      dsimp only [eflip3, Equiv.coe_fn_mk]
      rw [score_not, score_not, score_not]
  have hneW : Nonempty (Fin t → Bool) := ⟨fun _ => false⟩
  have hneWW : Nonempty ((Fin t → Bool) × (Fin t → Bool)) := ⟨(fun _ => false, fun _ => false)⟩
  have h12 : avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
      max (score p.1) (score p.2.1)) = M 2 t := by
    rw [M_two_eq_avg_max, ← avg_congr_equiv (Equiv.prodAssoc (Fin t → Bool) (Fin t → Bool) (Fin t → Bool))]
    exact avg_fst hneW (fun q : (Fin t → Bool) × (Fin t → Bool) => max (score q.1) (score q.2))
  have h23 : avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
      max (score p.2.1) (score p.2.2)) = M 2 t := by
    rw [M_two_eq_avg_max]
    exact avg_snd hneW (fun q : (Fin t → Bool) × (Fin t → Bool) => max (score q.1) (score q.2))
  have h31 : avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
      max (score p.2.2) (score p.1)) = M 2 t := by
    let e13 : ((Fin t → Bool) × (Fin t → Bool)) × (Fin t → Bool) ≃
        (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) :=
      { toFun := fun q => (q.1.2, (q.2, q.1.1))
        invFun := fun p => ((p.2.2, p.1), p.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [M_two_eq_avg_max, ← avg_congr_equiv e13]
    exact avg_fst hneW (fun q : (Fin t → Bool) × (Fin t → Bool) => max (score q.1) (score q.2))
  have hs1 : avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) => score p.1) = 0 := by
    rw [avg_fst hneWW, avg_score_eq_zero]
  have hs2 : avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) => score p.2.1) = 0 := by
    rw [avg_snd hneW (fun q : (Fin t → Bool) × (Fin t → Bool) => score q.1),
      avg_fst hneW, avg_score_eq_zero]
  have hs3 : avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) => score p.2.2) = 0 := by
    rw [avg_snd hneW (fun q : (Fin t → Bool) × (Fin t → Bool) => score q.2),
      avg_snd hneW, avg_score_eq_zero]
  have hsum : M 3 t + M 3 t = 3 * M 2 t := by
    calc M 3 t + M 3 t
        = avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
            max (score p.1) (max (score p.2.1) (score p.2.2))) +
          avg (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
            max (-score p.1) (max (-score p.2.1) (-score p.2.2))) :=
          congrArg₂ (· + ·) hM3 hM3_neg
      _ = 3 * M 2 t := by
          rw [← avg_add,
            avg_congr (fun p : (Fin t → Bool) × ((Fin t → Bool) × (Fin t → Bool)) =>
              three_max_id (score p.1) (score p.2.1) (score p.2.2)),
            avg_sub, avg_add, avg_add, avg_add, avg_add, h12, h23, h31, hs1, hs2, hs3]
          ring
  linarith

private lemma M_three_lower (t : ℕ) : (3 / 4 : ℝ) * Real.sqrt (t : ℝ) ≤ M 3 t := by
  rw [M_three_eq]
  linarith [M_two_lower t]

private lemma M_two_one : M 2 1 = 1 / 2 := by
  have hcb : Nat.centralBinom 1 = 2 := by decide
  rw [M_two, hcb]
  norm_num

private lemma M_three_one : M 3 1 = 3 / 4 := by
  rw [M_three_eq, M_two_one]
  norm_num

private lemma avg_slice_left {k l t : ℕ} (hl : 0 < l) (j : Fin l) :
    avg (fun u : Fin k × Fin l → Fin t → Bool => best (fun i => score (u (i, j)))) = M k t := by
  let e : (Fin l → Fin k → Fin t → Bool) ≃ (Fin k × Fin l → Fin t → Bool) :=
    { toFun := fun g p => g p.2 p.1
      invFun := fun u j' i => u (i, j')
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← avg_congr_equiv e]
  exact avg_pi_coord ⟨fun _ _ => false⟩ hl j
    (fun a : Fin k → Fin t → Bool => best (fun i => score (a i)))

private lemma M_mul_add (k l s t : ℕ) (hk : 0 < k) (hl : 0 < l) :
    M k s + M l t ≤ M (k * l) (s + t) := by
  let i0 : Fin k := ⟨0, hk⟩
  let j0 : Fin l := ⟨0, hl⟩
  let e : (Fin (k * l) → Fin (s + t) → Bool) ≃
      (Fin k × Fin l → Fin s → Bool) × (Fin k × Fin l → Fin t → Bool) :=
    { toFun := fun a =>
        (fun p r => a (finProdFinEquiv p) (Fin.castAdd t r),
         fun p r => a (finProdFinEquiv p) (Fin.natAdd s r))
      invFun := fun uv idx r =>
        Sum.elim (uv.1 (finProdFinEquiv.symm idx)) (uv.2 (finProdFinEquiv.symm idx))
          (finSumFinEquiv.symm r)
      left_inv := fun a => funext fun idx => funext fun r => by
        dsimp only
        rcases hr : finSumFinEquiv.symm r with r₁ | r₂
        · have hr' : r = Fin.castAdd t r₁ := by simpa using congrArg finSumFinEquiv hr
          simp only [Sum.elim_inl, Equiv.apply_symm_apply, ← hr']
        · have hr' : r = Fin.natAdd s r₂ := by simpa using congrArg finSumFinEquiv hr
          simp only [Sum.elim_inr, Equiv.apply_symm_apply, ← hr']
      right_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun _ => funext fun _ => by
          simp only [Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl])
        (funext fun _ => funext fun _ => by
          simp only [Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]) }
  have hMkl : M (k * l) (s + t) =
      avg (fun uv : (Fin k × Fin l → Fin s → Bool) × (Fin k × Fin l → Fin t → Bool) =>
        best (fun p : Fin k × Fin l => score (uv.1 p) + score (uv.2 p))) := by
    rw [M, ← avg_congr_equiv e.symm]
    refine avg_congr fun uv => ?_
    rw [← best_congr_equiv ⟨(i0, j0)⟩ ⟨finProdFinEquiv (i0, j0)⟩ finProdFinEquiv]
    congr 1
    funext p
    unfold score
    rw [Fin.sum_univ_add]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    simp only [Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]
  let iStar (u : Fin k × Fin l → Fin s → Bool) (j : Fin l) : Fin k :=
    Classical.choose (exists_eq_best ⟨i0⟩ (fun i => score (u (i, j))))
  have hiStar : ∀ (u : Fin k × Fin l → Fin s → Bool) (j : Fin l),
      best (fun i => score (u (i, j))) = score (u (iStar u j, j)) :=
    fun u j => Classical.choose_spec (exists_eq_best ⟨i0⟩ (fun i => score (u (i, j))))
  let Φ (u : Fin k × Fin l → Fin s → Bool) :
      (Fin k × Fin l → Fin t → Bool) ≃ (Fin k × Fin l → Fin t → Bool) :=
    { toFun := fun v p => v (Equiv.swap i0 (iStar u p.2) p.1, p.2)
      invFun := fun v p => v (Equiv.swap i0 (iStar u p.2) p.1, p.2)
      left_inv := fun v => funext fun p => by
        dsimp only
        have hsw := Equiv.symm_apply_apply (Equiv.swap i0 (iStar u p.2)) p.1
        rw [Equiv.symm_swap] at hsw
        rw [hsw]
      right_inv := fun v => funext fun p => by
        dsimp only
        have hsw := Equiv.symm_apply_apply (Equiv.swap i0 (iStar u p.2)) p.1
        rw [Equiv.symm_swap] at hsw
        rw [hsw] }
  let jStar (v : Fin k × Fin l → Fin t → Bool) : Fin l :=
    Classical.choose (exists_eq_best ⟨j0⟩ (fun j => score (v (i0, j))))
  have hjStar : ∀ (v : Fin k × Fin l → Fin t → Bool),
      best (fun j => score (v (i0, j))) = score (v (i0, jStar v)) :=
    fun v => Classical.choose_spec (exists_eq_best ⟨j0⟩ (fun j => score (v (i0, j))))
  have hstep : ∀ u : Fin k × Fin l → Fin s → Bool,
      avg (fun v : Fin k × Fin l → Fin t → Bool =>
        best (fun i => score (u (i, jStar v))) + best (fun j => score (v (i0, j)))) ≤
      avg (fun v : Fin k × Fin l → Fin t → Bool =>
        best (fun p : Fin k × Fin l => score (u p) + score (v p))) := by
    intro u
    rw [← avg_congr_equiv (Φ u)
      (fun v : Fin k × Fin l → Fin t → Bool =>
        best (fun p : Fin k × Fin l => score (u p) + score (v p)))]
    refine avg_le_avg fun v => ?_
    have hp := le_best
      (fun p : Fin k × Fin l => score (u p) + score (Φ u v p))
      (iStar u (jStar v), jStar v)
    dsimp only [Φ, Equiv.coe_fn_mk] at hp
    rw [Equiv.swap_apply_right, ← hiStar u (jStar v), ← hjStar v] at hp
    exact hp
  have havg_le : avg (fun uv : (Fin k × Fin l → Fin s → Bool) × (Fin k × Fin l → Fin t → Bool) =>
      best (fun i => score (uv.1 (i, jStar uv.2))) + best (fun j => score (uv.2 (i0, j)))) ≤
      M (k * l) (s + t) := by
    rw [hMkl, avg_prod, avg_prod]
    exact avg_le_avg hstep
  rw [avg_add, avg_prod_right] at havg_le
  have hfirst : avg (fun v : Fin k × Fin l → Fin t → Bool =>
      avg (fun u : Fin k × Fin l → Fin s → Bool => best (fun i => score (u (i, jStar v))))) =
      M k s := by
    rw [avg_congr fun v => avg_slice_left hl (jStar v)]
    exact avg_const (⟨fun (_ : Fin k × Fin l) (_ : Fin t) => false⟩ :
      Nonempty (Fin k × Fin l → Fin t → Bool)) (M k s)
  have hsecond : avg (fun uv : (Fin k × Fin l → Fin s → Bool) × (Fin k × Fin l → Fin t → Bool) =>
      best (fun j => score (uv.2 (i0, j)))) = M l t := by
    rw [avg_snd (⟨fun (_ : Fin k × Fin l) (_ : Fin s) => false⟩ :
      Nonempty (Fin k × Fin l → Fin s → Bool))
      (fun v : Fin k × Fin l → Fin t → Bool => best (fun j => score (v (i0, j))))]
    let ecomm : (Fin l × Fin k → Fin t → Bool) ≃ (Fin k × Fin l → Fin t → Bool) :=
      { toFun := fun v p => v (p.2, p.1)
        invFun := fun v p => v (p.2, p.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← avg_congr_equiv ecomm]
    exact avg_slice_left hk i0
  rw [hfirst, hsecond] at havg_le
  exact havg_le

private lemma M_pow_le {k a : ℕ} (hk : 0 < k) :
    ∀ m : ℕ, (m : ℝ) * M k a ≤ M (k ^ m) (m * a)
  | 0 => by simp [M_one]
  | m + 1 => by
    have ih := M_pow_le (a := a) hk m
    have hmul := M_mul_add (k ^ m) k (m * a) a (Nat.pow_pos hk) hk
    rw [← pow_succ, ← Nat.succ_mul] at hmul
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private lemma M_mul_pow_le {k₁ k₂ a₁ a₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (m₁ m₂ : ℕ) :
    (m₁ : ℝ) * M k₁ a₁ + (m₂ : ℝ) * M k₂ a₂ ≤
      M (k₁ ^ m₁ * k₂ ^ m₂) (m₁ * a₁ + m₂ * a₂) :=
  le_trans (add_le_add (M_pow_le hk₁ m₁) (M_pow_le hk₂ m₂))
    (M_mul_add (k₁ ^ m₁) (k₂ ^ m₂) (m₁ * a₁) (m₂ * a₂) (Nat.pow_pos hk₁) (Nat.pow_pos hk₂))

private lemma exp_avg_le_avg_exp {Ω : Type*} [Fintype Ω] (hΩ : Nonempty Ω) (g : Ω → ℝ) :
    Real.exp (avg g) ≤ avg (fun w => Real.exp (g w)) := by
  have hpt : ∀ w : Ω, Real.exp (avg g) * (g w - avg g + 1) ≤ Real.exp (g w) := by
    intro w
    have h1 := Real.add_one_le_exp (g w - avg g)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (avg g)))
    rw [← Real.exp_add, show avg g + (g w - avg g) = g w by ring] at h2
    exact h2
  have havg := avg_le_avg hpt
  rw [avg_const_mul, avg_add, avg_sub, avg_const hΩ (avg g), avg_const hΩ 1] at havg
  linarith

private lemma avg_exp_score (lam : ℝ) :
    ∀ t : ℕ, avg (fun w : Fin t → Bool => Real.exp (lam * score w)) = (Real.cosh lam) ^ t
  | 0 => by
    have h1 : ∀ w : Fin 0 → Bool, Real.exp (lam * score w) = 1 := by
      intro w
      simp [score]
    rw [avg_congr h1, avg_const ⟨fun i => Fin.elim0 i⟩, pow_zero]
  | t + 1 => by
    rw [← avg_congr_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Bool))]
    have hsplit : ∀ p : Bool × (Fin t → Bool),
        Real.exp (lam * score (Fin.consEquiv (fun _ : Fin (t + 1) => Bool) p)) =
          Real.exp (lam * (if p.1 then 1 else -1)) * Real.exp (lam * score p.2) := by
      intro ⟨b, w⟩
      have hs : score (Fin.cons b w) = (if b then 1 else -1) + score w := by
        unfold score
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      change Real.exp (lam * score (Fin.cons b w)) = _
      rw [hs, mul_add, Real.exp_add]
    rw [avg_congr hsplit,
      avg_mul_prod (fun b : Bool => Real.exp (lam * (if b then 1 else -1)))
        (fun w : Fin t → Bool => Real.exp (lam * score w)),
      avg_exp_score lam t, pow_succ']
    congr 1
    unfold avg
    rw [Fintype.sum_bool, Fintype.card_bool, Real.cosh_eq]
    simp

private lemma M_upper (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    M k t ≤ min (t : ℝ) (Real.sqrt (2 * (t : ℝ) * Real.log (k : ℝ))) := by
  refine le_min ?_ ?_
  · rw [M]
    calc avg (fun a : Fin k → Fin t → Bool => best (fun i => score (a i)))
        ≤ avg (fun _ : Fin k → Fin t → Bool => (t : ℝ)) :=
          avg_le_avg fun a => best_le ⟨⟨0, hk⟩⟩ fun i => score_le (a i)
      _ = (t : ℝ) := avg_const ⟨fun _ _ => false⟩ (t : ℝ)
  · by_cases hk1 : k = 1
    · subst hk1
      rw [M_one]
      exact Real.sqrt_nonneg _
    · have hk2 : 1 < k := by omega
      let x := Real.log (k : ℝ)
      have hx : 0 < x := Real.log_pos (by exact_mod_cast hk2)
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      let lam := Real.sqrt (2 * x / (t : ℝ))
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
      have hlam_sq : lam ^ 2 = 2 * x / (t : ℝ) := Real.sq_sqrt (by positivity)
      have hcosh_nonneg : 0 ≤ Real.cosh lam := by
        rw [Real.cosh_eq]
        positivity
      have hchain : Real.exp (lam * M k t) ≤ Real.exp (x + (t : ℝ) * (lam ^ 2 / 2)) := by
        calc Real.exp (lam * M k t)
            = Real.exp (avg (fun a : Fin k → Fin t → Bool =>
                lam * best (fun i => score (a i)))) := by
              rw [M, ← avg_const_mul]
          _ ≤ avg (fun a : Fin k → Fin t → Bool =>
                Real.exp (lam * best (fun i => score (a i)))) :=
              exp_avg_le_avg_exp ⟨fun _ _ => false⟩ _
          _ ≤ avg (fun a : Fin k → Fin t → Bool =>
                ∑ i : Fin k, Real.exp (lam * score (a i))) := by
              refine avg_le_avg fun a => ?_
              obtain ⟨i0, hi0⟩ := exists_eq_best ⟨⟨0, hk⟩⟩ (fun i => score (a i))
              rw [hi0]
              exact Finset.single_le_sum (f := fun i : Fin k => Real.exp (lam * score (a i)))
                (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i0)
          _ = ∑ i : Fin k, avg (fun a : Fin k → Fin t → Bool =>
                Real.exp (lam * score (a i))) := by
              unfold avg
              rw [Finset.sum_comm, Finset.sum_div]
          _ = (k : ℝ) * avg (fun w : Fin t → Bool => Real.exp (lam * score w)) := by
              have hcoord : ∀ i : Fin k,
                  avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * score (a i))) =
                    avg (fun w : Fin t → Bool => Real.exp (lam * score w)) :=
                fun i => avg_pi_coord ⟨fun _ => false⟩ hk i
                  (fun w => Real.exp (lam * score w))
              rw [Finset.sum_congr rfl fun i _ => hcoord i, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ = (k : ℝ) * (Real.cosh lam) ^ t := by rw [avg_exp_score]
          _ ≤ (k : ℝ) * (Real.exp (lam ^ 2 / 2)) ^ t :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hcosh_nonneg (Real.cosh_le_exp_half_sq lam) t)
                (Nat.cast_nonneg k)
          _ = Real.exp x * Real.exp ((t : ℝ) * (lam ^ 2 / 2)) := by
              dsimp only [x]
              rw [Real.exp_log (Nat.cast_pos.mpr hk), Real.exp_nat_mul]
          _ = Real.exp (x + (t : ℝ) * (lam ^ 2 / 2)) := (Real.exp_add _ _).symm
      have hlin : lam * M k t ≤ 2 * x := by
        have h1 := Real.exp_le_exp.mp hchain
        have h2 : x + (t : ℝ) * (lam ^ 2 / 2) = 2 * x := by
          rw [hlam_sq]
          calc x + (t : ℝ) * (2 * x / (t : ℝ) / 2)
              = x + ((t : ℝ) * (2 * x / (t : ℝ))) / 2 := by ring
            _ = x + (2 * x) / 2 := by rw [mul_div_cancel₀ _ htR.ne']
            _ = 2 * x := by ring
        linarith
      have hprod : lam * Real.sqrt (2 * (t : ℝ) * x) = 2 * x := by
        dsimp only [lam]
        rw [← Real.sqrt_mul (by positivity)]
        have hmul : 2 * x / (t : ℝ) * (2 * (t : ℝ) * x) = (2 * x) ^ 2 := by
          calc 2 * x / (t : ℝ) * (2 * (t : ℝ) * x)
              = (2 * x / (t : ℝ) * (t : ℝ)) * (2 * x) := by ring
            _ = (2 * x) * (2 * x) := by rw [div_mul_cancel₀ _ htR.ne']
            _ = (2 * x) ^ 2 := by ring
        rw [hmul, Real.sqrt_sq (by positivity)]
      have hfin : lam * M k t ≤ lam * Real.sqrt (2 * (t : ℝ) * x) := by
        rw [hprod]
        exact hlin
      exact le_of_mul_le_mul_left hfin hlam_pos

private lemma sqrt_mul_succ_ge (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) + 2 / 5 ≤ Real.sqrt ((q : ℝ) * ((q : ℝ) + 1)) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  apply Real.le_sqrt_of_sq_le
  nlinarith

private lemma weighted_sqrt_sq_ge {m q r t : ℕ} (hq : 1 ≤ q) (hr : r ≤ m) (ht : m * q + r = t) :
    (9 / 10 : ℝ) * (m : ℝ) * (t : ℝ) ≤
      ((r : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m - r : ℕ) : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
  let a : ℝ := (r : ℝ)
  let b : ℝ := ((m - r : ℕ) : ℝ)
  let qR : ℝ := (q : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg r
  have hb : 0 ≤ b := Nat.cast_nonneg (m - r)
  have hq1 : 1 ≤ qR := by dsimp only [qR]; exact_mod_cast hq
  have hq0 : 0 ≤ qR := by linarith
  have hab : a + b = (m : ℝ) := by
    dsimp only [a, b]
    rw [Nat.cast_sub hr]
    ring
  have htR : (m : ℝ) * qR + a = (t : ℝ) := by
    have h : ((m * q + r : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast ht
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have hcross : qR + 2 / 5 ≤ Real.sqrt (qR + 1) * Real.sqrt qR := by
    rw [mul_comm, ← Real.sqrt_mul hq0]
    exact sqrt_mul_succ_ge q hq
  have hsq1 : Real.sqrt (qR + 1) ^ 2 = qR + 1 := Real.sq_sqrt (by positivity)
  have hsq0 : Real.sqrt qR ^ 2 = qR := Real.sq_sqrt hq0
  have hexp : a ^ 2 * (qR + 1) + b ^ 2 * qR + 2 * a * b * (qR + 2 / 5) ≤
      (a * Real.sqrt (qR + 1) + b * Real.sqrt qR) ^ 2 := by
    have hmul : 2 * a * b * (qR + 2 / 5) ≤
        2 * a * b * (Real.sqrt (qR + 1) * Real.sqrt qR) :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    have hid : (a * Real.sqrt (qR + 1) + b * Real.sqrt qR) ^ 2 =
        a ^ 2 * Real.sqrt (qR + 1) ^ 2 + b ^ 2 * Real.sqrt qR ^ 2 +
          2 * a * b * (Real.sqrt (qR + 1) * Real.sqrt qR) := by ring
    rw [hid, hsq1, hsq0]
    linarith
  have hpoly : (9 / 10 : ℝ) * (a + b) * ((a + b) * qR + a) ≤
      a ^ 2 * (qR + 1) + b ^ 2 * qR + 2 * a * b * (qR + 2 / 5) := by
    have hdiff :
        a ^ 2 * (qR + 1) + b ^ 2 * qR + 2 * a * b * (qR + 2 / 5) -
          (9 / 10 : ℝ) * (a + b) * ((a + b) * qR + a) =
        (1 / 10 : ℝ) * (a + b) ^ 2 * (qR - 1) + (1 / 10 : ℝ) * (2 * a ^ 2 + a * b + b ^ 2) := by
      ring
    have hnonneg : 0 ≤ (1 / 10 : ℝ) * (a + b) ^ 2 * (qR - 1) +
        (1 / 10 : ℝ) * (2 * a ^ 2 + a * b + b ^ 2) := by
      have hqsub : 0 ≤ qR - 1 := by linarith
      positivity
    linarith
  rw [← htR, ← hab]
  exact le_trans hpoly hexp

private lemma M_lower (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    min (Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2) (Real.sqrt 2 / 2 * (t : ℝ)) ≤ M k t := by
  have hlog2 : Real.log 2 < 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 < 10987 / 10000 := by linarith [Real.log_three_lt_d9]
  have hlog32 : Real.log 3 - Real.log 2 < 4055 / 10000 := by
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  by_cases hk1 : k = 1
  · subst hk1
    refine le_trans (min_le_left _ _) ?_
    simp [M_one]
  · by_cases hk2 : k = 2
    · subst hk2
      refine le_trans (min_le_left _ _) (le_trans ?_ (M_two_lower t))
      refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
      rw [Nat.cast_ofNat]
      calc (t : ℝ) * Real.log 2 ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) ht0
        _ = (t : ℝ) := mul_one _
    · by_cases hk3 : k = 3
      · subst hk3
        refine le_trans (min_le_left _ _) (le_trans ?_ (M_three_lower t))
        rw [Nat.cast_ofNat]
        have hsq : (Real.sqrt ((t : ℝ) * Real.log 3) / 2) ^ 2 ≤
            ((3 / 4 : ℝ) * Real.sqrt (t : ℝ)) ^ 2 := by
          have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg ht0 hlog3_nonneg), Real.sq_sqrt ht0]
          have hmul : (t : ℝ) * Real.log 3 ≤ (t : ℝ) * (9 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) ht0
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      · have hk4 : 4 ≤ k := by omega
        by_cases h3t : 3 ^ t ≤ k
        · refine le_trans (min_le_right _ _) ?_
          have hsqrt2 : Real.sqrt 2 / 2 ≤ 3 / 4 := by
            have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
          calc Real.sqrt 2 / 2 * (t : ℝ)
              ≤ (3 / 4 : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hsqrt2 ht0
            _ = (t : ℝ) * M 3 1 := by rw [M_three_one]; ring
            _ ≤ M (3 ^ t) (t * 1) := M_pow_le (by omega) t
            _ = M (3 ^ t) t := by rw [mul_one]
            _ ≤ M k t := M_mono_k (Nat.pow_pos (by omega)) h3t
        · push Not at h3t
          by_cases h2t : 2 ^ t ≤ k
          · refine le_trans (min_le_left _ _) ?_
            have ht2 : 2 ≤ t := by
              by_contra hlt
              have ht1 : t = 1 := by omega
              subst ht1
              omega
            have hex : ∃ b : ℕ, k < 3 ^ b * 2 ^ (t - b) := ⟨t, by simpa using h3t⟩
            let b := Nat.find hex
            have hb_spec : k < 3 ^ b * 2 ^ (t - b) := Nat.find_spec hex
            have hb_le : b ≤ t := Nat.find_min' hex (by simpa using h3t)
            have hb_ne : b ≠ 0 := by
              intro h0
              have h := hb_spec
              rw [h0] at h
              simp at h
              omega
            let a := b - 1
            have ha_lt : a < t := by omega
            have hab : a + 1 = b := by omega
            have ha_lo : 3 ^ a * 2 ^ (t - a) ≤ k :=
              Nat.le_of_not_lt (Nat.find_min hex (by omega : a < b))
            have ha_hi : k < 3 ^ (a + 1) * 2 ^ (t - (a + 1)) := by rwa [hab]
            have hM : (2 * (t : ℝ) + (a : ℝ)) / 4 ≤ M k t := by
              have h1 := M_mul_pow_le (k₁ := 3) (k₂ := 2) (a₁ := 1) (a₂ := 1)
                (by omega) (by omega) a (t - a)
              have hlen : a * 1 + (t - a) * 1 = t := by omega
              rw [hlen, M_three_one, M_two_one, Nat.cast_sub (by omega : a ≤ t)] at h1
              have h2 : M (3 ^ a * 2 ^ (t - a)) t ≤ M k t :=
                M_mono_k (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) ha_lo
              linarith
            have hlog_k : Real.log (k : ℝ) ≤
                (t : ℝ) * (6932 / 10000) + ((a : ℝ) + 1) * (4055 / 10000) := by
              have hk_le : (k : ℝ) ≤ (3 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (t - (a + 1)) := by
                exact_mod_cast le_of_lt ha_hi
              have h1 : Real.log (k : ℝ) ≤
                  Real.log ((3 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (t - (a + 1))) :=
                Real.log_le_log (Nat.cast_pos.mpr hk) hk_le
              rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
                Real.log_pow, Real.log_pow,
                Nat.cast_sub (by omega : a + 1 ≤ t), Nat.cast_add, Nat.cast_one] at h1
              have hrew : ((a : ℝ) + 1) * Real.log 3 + ((t : ℝ) - ((a : ℝ) + 1)) * Real.log 2 =
                  (t : ℝ) * Real.log 2 + ((a : ℝ) + 1) * (Real.log 3 - Real.log 2) := by ring
              have h2 : (t : ℝ) * Real.log 2 ≤ (t : ℝ) * (6932 / 10000) :=
                mul_le_mul_of_nonneg_left (le_of_lt hlog2) ht0
              have h3 : ((a : ℝ) + 1) * (Real.log 3 - Real.log 2) ≤
                  ((a : ℝ) + 1) * (4055 / 10000) :=
                mul_le_mul_of_nonneg_left (le_of_lt hlog32) (by positivity)
              linarith
            have hsq : (Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2) ^ 2 ≤
                ((2 * (t : ℝ) + (a : ℝ)) / 4) ^ 2 := by
              rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg ht0 hlogk_nonneg)]
              have hmul : (t : ℝ) * Real.log (k : ℝ) ≤
                  (t : ℝ) * ((t : ℝ) * (6932 / 10000) + ((a : ℝ) + 1) * (4055 / 10000)) :=
                mul_le_mul_of_nonneg_left hlog_k ht0
              have ht2R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
              have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
              have hgap : (2 * (t : ℝ) + (a : ℝ)) ^ 2 -
                  4 * ((t : ℝ) * ((t : ℝ) * (6932 / 10000) + ((a : ℝ) + 1) * (4055 / 10000))) =
                  (12272 / 10000 : ℝ) * (t : ℝ) * ((t : ℝ) - 2) + (8324 / 10000 : ℝ) * (t : ℝ) +
                    (23780 / 10000 : ℝ) * (t : ℝ) * (a : ℝ) + (a : ℝ) ^ 2 := by ring
              have hnonneg : 0 ≤ (12272 / 10000 : ℝ) * (t : ℝ) * ((t : ℝ) - 2) +
                  (8324 / 10000 : ℝ) * (t : ℝ) +
                  (23780 / 10000 : ℝ) * (t : ℝ) * (a : ℝ) + (a : ℝ) ^ 2 := by
                have htsub : 0 ≤ (t : ℝ) - 2 := by linarith
                positivity
              linarith
            exact le_trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq) hM
          · push Not at h2t
            refine le_trans (min_le_left _ _) ?_
            let m := Nat.log 2 k
            have hm2 : 2 ≤ m := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ k)
            have hmt : m < t := Nat.log_lt_of_lt_pow (by omega) h2t
            have hpow_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
            have hlt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) k
            let q := t / m
            let r := t % m
            have hqr : m * q + r = t := Nat.div_add_mod t m
            have hrm : r < m := Nat.mod_lt t (by omega)
            have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
            let S : ℝ := (r : ℝ) * Real.sqrt ((q : ℝ) + 1) +
              ((m - r : ℕ) : ℝ) * Real.sqrt (q : ℝ)
            have hS0 : 0 ≤ S := by
              dsimp only [S]
              positivity
            have hS_sq : (9 / 10 : ℝ) * (m : ℝ) * (t : ℝ) ≤ S ^ 2 :=
              weighted_sqrt_sq_ge hq1 (le_of_lt hrm) hqr
            by_cases hk_mid : k < 3 * 2 ^ (m - 1)
            · have hM : S / 2 ≤ M k t := by
                have h1 := M_mul_pow_le (k₁ := 2) (k₂ := 2) (a₁ := q + 1) (a₂ := q)
                  (by omega) (by omega) r (m - r)
                have hlen : r * (q + 1) + (m - r) * q = t := by
                  calc r * (q + 1) + (m - r) * q
                      = (r + (m - r)) * q + r := by ring
                    _ = m * q + r := by rw [Nat.add_sub_of_le (le_of_lt hrm)]
                    _ = t := hqr
                have hpow2 : 2 ^ r * 2 ^ (m - r) = 2 ^ m := by
                  rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrm)]
                rw [hpow2, hlen] at h1
                have h2 : M (2 ^ m) t ≤ M k t := M_mono_k (Nat.pow_pos (by omega)) hpow_le
                have h3 : (r : ℝ) * (Real.sqrt ((q + 1 : ℕ) : ℝ) / 2) ≤ (r : ℝ) * M 2 (q + 1) :=
                  mul_le_mul_of_nonneg_left (M_two_lower (q + 1)) (Nat.cast_nonneg r)
                have h4 : ((m - r : ℕ) : ℝ) * (Real.sqrt (q : ℝ) / 2) ≤
                    ((m - r : ℕ) : ℝ) * M 2 q :=
                  mul_le_mul_of_nonneg_left (M_two_lower q) (Nat.cast_nonneg (m - r))
                rw [Nat.cast_add, Nat.cast_one] at h3
                have halg : S / 2 = (r : ℝ) * (Real.sqrt ((q : ℝ) + 1) / 2) +
                    ((m - r : ℕ) : ℝ) * (Real.sqrt (q : ℝ) / 2) := by
                  dsimp only [S]
                  ring
                linarith
              have hlog_k : Real.log (k : ℝ) ≤ (9 / 10 : ℝ) * (m : ℝ) := by
                have hk_le : (k : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ m := by
                  have hk_nat : (k : ℝ) ≤ 3 * (2 : ℝ) ^ (m - 1) := by
                    exact_mod_cast le_of_lt hk_mid
                  have h2m : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
                    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
                  linarith
                have h1 : Real.log (k : ℝ) ≤ Real.log ((3 / 2 : ℝ) * (2 : ℝ) ^ m) :=
                  Real.log_le_log (Nat.cast_pos.mpr hk) hk_le
                rw [Real.log_mul (by norm_num) (ne_of_gt (by positivity)),
                  Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h1
                have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
                have h2 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * (6932 / 10000) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg m)
                linarith
              have hsq : (Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2) ^ 2 ≤ (S / 2) ^ 2 := by
                rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg ht0 hlogk_nonneg)]
                have hmul : (t : ℝ) * Real.log (k : ℝ) ≤ (9 / 10 : ℝ) * (m : ℝ) * (t : ℝ) := by
                  calc (t : ℝ) * Real.log (k : ℝ)
                      ≤ (t : ℝ) * ((9 / 10 : ℝ) * (m : ℝ)) :=
                        mul_le_mul_of_nonneg_left hlog_k ht0
                    _ = (9 / 10 : ℝ) * (m : ℝ) * (t : ℝ) := by ring
                linarith
              exact le_trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq) hM
            · push Not at hk_mid
              have hlog_k : Real.log (k : ℝ) ≤ ((m : ℝ) + 1) * (6932 / 10000) := by
                have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
                  exact_mod_cast le_of_lt hlt_pow
                have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
                  Real.log_le_log (Nat.cast_pos.mpr hk) hk_le
                rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
                have h2 : ((m : ℝ) + 1) * Real.log 2 ≤ ((m : ℝ) + 1) * (6932 / 10000) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hlog2) (by positivity)
                linarith
              by_cases hr0 : r = 0
              · have ht_eq : m * q = t := by omega
                have hM : ((2 * (m : ℝ) + 1) / 4) * Real.sqrt (q : ℝ) ≤ M k t := by
                  have h1 := M_mul_pow_le (k₁ := 3) (k₂ := 2) (a₁ := q) (a₂ := q)
                    (by omega) (by omega) 1 (m - 1)
                  have hlen : 1 * q + (m - 1) * q = t := by
                    calc 1 * q + (m - 1) * q
                        = (1 + (m - 1)) * q := by ring
                      _ = m * q := by rw [Nat.add_sub_of_le (by omega : 1 ≤ m)]
                      _ = t := ht_eq
                  rw [pow_one, hlen, Nat.cast_one] at h1
                  have h2 : M (3 * 2 ^ (m - 1)) t ≤ M k t :=
                    M_mono_k (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hk_mid
                  have h3 : (1 : ℝ) * ((3 / 4 : ℝ) * Real.sqrt (q : ℝ)) ≤ (1 : ℝ) * M 3 q :=
                    mul_le_mul_of_nonneg_left (M_three_lower q) (by norm_num)
                  have h4 : ((m - 1 : ℕ) : ℝ) * (Real.sqrt (q : ℝ) / 2) ≤
                      ((m - 1 : ℕ) : ℝ) * M 2 q :=
                    mul_le_mul_of_nonneg_left (M_two_lower q) (Nat.cast_nonneg (m - 1))
                  have halg : ((2 * (m : ℝ) + 1) / 4) * Real.sqrt (q : ℝ) =
                      (1 : ℝ) * ((3 / 4 : ℝ) * Real.sqrt (q : ℝ)) +
                        ((m - 1 : ℕ) : ℝ) * (Real.sqrt (q : ℝ) / 2) := by
                    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
                    ring
                  linarith
                have hsq : (Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2) ^ 2 ≤
                    (((2 * (m : ℝ) + 1) / 4) * Real.sqrt (q : ℝ)) ^ 2 := by
                  rw [div_pow, mul_pow, div_pow, div_mul_eq_mul_div,
                    Real.sq_sqrt (mul_nonneg ht0 hlogk_nonneg),
                    Real.sq_sqrt (Nat.cast_nonneg q)]
                  have htR : (t : ℝ) = (m : ℝ) * (q : ℝ) := by
                    have h : ((m * q : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast ht_eq
                    simpa only [Nat.cast_mul] using h.symm
                  rw [htR]
                  have hmul : (m : ℝ) * (q : ℝ) * Real.log (k : ℝ) ≤
                      (m : ℝ) * (q : ℝ) * (((m : ℝ) + 1) * (6932 / 10000)) :=
                    mul_le_mul_of_nonneg_left hlog_k (by positivity)
                  have hgap : (2 * (m : ℝ) + 1) ^ 2 * (q : ℝ) -
                      4 * ((m : ℝ) * (q : ℝ) * (((m : ℝ) + 1) * (6932 / 10000))) =
                      (q : ℝ) * ((12272 / 10000 : ℝ) * (m : ℝ) ^ 2 +
                        (12272 / 10000 : ℝ) * (m : ℝ) + 1) := by ring
                  have hnonneg : 0 ≤ (q : ℝ) * ((12272 / 10000 : ℝ) * (m : ℝ) ^ 2 +
                      (12272 / 10000 : ℝ) * (m : ℝ) + 1) := by positivity
                  linarith
                exact le_trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq) hM
              · have hr1 : 1 ≤ r := by omega
                have hM : (S + (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) + 1)) / 2 ≤ M k t := by
                  have h1 := M_mul_pow_le (k₁ := 2) (k₂ := 2) (a₁ := q + 1) (a₂ := q)
                    (by omega) (by omega) (r - 1) (m - r)
                  have h2 := M_mul_add 3 (2 ^ (r - 1) * 2 ^ (m - r))
                    (q + 1) ((r - 1) * (q + 1) + (m - r) * q)
                    (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
                  have hpow3 : 3 * (2 ^ (r - 1) * 2 ^ (m - r)) = 3 * 2 ^ (m - 1) := by
                    rw [← pow_add, show r - 1 + (m - r) = m - 1 by omega]
                  have hlen : (q + 1) + ((r - 1) * (q + 1) + (m - r) * q) = t := by
                    calc (q + 1) + ((r - 1) * (q + 1) + (m - r) * q)
                        = (1 + (r - 1)) * (q + 1) + (m - r) * q := by ring
                      _ = r * (q + 1) + (m - r) * q := by rw [Nat.add_sub_of_le hr1]
                      _ = (r + (m - r)) * q + r := by ring
                      _ = m * q + r := by rw [Nat.add_sub_of_le (le_of_lt hrm)]
                      _ = t := hqr
                  rw [hpow3, hlen] at h2
                  have h3 : M (3 * 2 ^ (m - 1)) t ≤ M k t :=
                    M_mono_k (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hk_mid
                  have h4 : (3 / 4 : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ) ≤ M 3 (q + 1) :=
                    M_three_lower (q + 1)
                  have h5 : ((r - 1 : ℕ) : ℝ) * (Real.sqrt ((q + 1 : ℕ) : ℝ) / 2) ≤
                      ((r - 1 : ℕ) : ℝ) * M 2 (q + 1) :=
                    mul_le_mul_of_nonneg_left (M_two_lower (q + 1)) (Nat.cast_nonneg (r - 1))
                  have h6 : ((m - r : ℕ) : ℝ) * (Real.sqrt (q : ℝ) / 2) ≤
                      ((m - r : ℕ) : ℝ) * M 2 q :=
                    mul_le_mul_of_nonneg_left (M_two_lower q) (Nat.cast_nonneg (m - r))
                  rw [Nat.cast_add, Nat.cast_one] at h4 h5
                  have halg : (S + (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) + 1)) / 2 =
                      (3 / 4 : ℝ) * Real.sqrt ((q : ℝ) + 1) +
                        ((r - 1 : ℕ) : ℝ) * (Real.sqrt ((q : ℝ) + 1) / 2) +
                        ((m - r : ℕ) : ℝ) * (Real.sqrt (q : ℝ) / 2) := by
                    dsimp only [S]
                    rw [Nat.cast_sub hr1, Nat.cast_one]
                    ring
                  linarith
                have hSt : (t : ℝ) ≤ S * Real.sqrt ((q : ℝ) + 1) := by
                  have hsq1 : Real.sqrt ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1) = (q : ℝ) + 1 :=
                    Real.mul_self_sqrt (by positivity)
                  have hsq0 : (q : ℝ) ≤ Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1) := by
                    calc (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
                          (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
                      _ ≤ Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1) :=
                          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
                            (Real.sqrt_nonneg _)
                  have hlenR : (r : ℝ) * ((q : ℝ) + 1) + ((m - r : ℕ) : ℝ) * (q : ℝ) = (t : ℝ) := by
                    have h : ((m * q + r : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast hqr
                    push_cast at h
                    rw [Nat.cast_sub (le_of_lt hrm), ← h]
                    ring
                  calc (t : ℝ) = (r : ℝ) * ((q : ℝ) + 1) + ((m - r : ℕ) : ℝ) * (q : ℝ) :=
                        hlenR.symm
                    _ ≤ (r : ℝ) * (Real.sqrt ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1)) +
                        ((m - r : ℕ) : ℝ) * (Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1)) := by
                      rw [hsq1]
                      exact add_le_add le_rfl
                        (mul_le_mul_of_nonneg_left hsq0 (Nat.cast_nonneg (m - r)))
                    _ = S * Real.sqrt ((q : ℝ) + 1) := by dsimp only [S]; ring
                have hsq : (Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2) ^ 2 ≤
                    ((S + (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) + 1)) / 2) ^ 2 := by
                  rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg ht0 hlogk_nonneg)]
                  have hmul : (t : ℝ) * Real.log (k : ℝ) ≤
                      (t : ℝ) * (((m : ℝ) + 1) * (6932 / 10000)) :=
                    mul_le_mul_of_nonneg_left hlog_k ht0
                  have hexp : (S + (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) + 1)) ^ 2 =
                      S ^ 2 + S * Real.sqrt ((q : ℝ) + 1) +
                        (1 / 4 : ℝ) * Real.sqrt ((q : ℝ) + 1) ^ 2 := by ring
                  rw [hexp]
                  have hqterm : 0 ≤ (1 / 4 : ℝ) * Real.sqrt ((q : ℝ) + 1) ^ 2 := by positivity
                  have hgap : (9 / 10 : ℝ) * (m : ℝ) * (t : ℝ) + (t : ℝ) -
                      (t : ℝ) * (((m : ℝ) + 1) * (6932 / 10000)) =
                      (t : ℝ) * ((2068 / 10000 : ℝ) * (m : ℝ) + (3068 / 10000 : ℝ)) := by ring
                  have hnonneg : 0 ≤
                      (t : ℝ) * ((2068 / 10000 : ℝ) * (m : ℝ) + (3068 / 10000 : ℝ)) := by
                    positivity
                  linarith
                exact le_trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq) hM

theorem OMA.solution : type_of% @OMA.S_mo_157736.main := by
  refine ⟨?_, M_two, M_mul_add⟩
  intro k t hk ht
  refine ⟨M_lower k t hk ht, ?_, M_upper k t hk ht⟩
  intro hlog
  have hmin : Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ Real.sqrt 2 / 2 * (t : ℝ) := by
    have hmul : (t : ℝ) * Real.log (k : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by
      calc (t : ℝ) * Real.log (k : ℝ)
          ≤ (t : ℝ) * (2 * (t : ℝ)) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)
        _ = 2 * (t : ℝ) ^ 2 := by ring
    have hsq : Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) ≤ Real.sqrt 2 * (t : ℝ) := by
      calc Real.sqrt ((t : ℝ) * Real.log (k : ℝ))
          ≤ Real.sqrt (2 * (t : ℝ) ^ 2) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt 2 * Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (t : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg t)]
    linarith
  have hlow := M_lower k t hk ht
  rw [min_eq_left hmin] at hlow
  exact hlow
