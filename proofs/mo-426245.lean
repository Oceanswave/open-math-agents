import OMAStatements.S_mo_426245
import Mathlib

-- Credit: @Oceanswave
/-! We verify the 16-element countermodel `A = (𝔽₂²) × (𝔽₂²)` with operation
`o((u, α), (v, β), (w, γ)) = (u + v + w, α + β + γ + ε(u, v, w) η)` for the equational theory of
the orthocenter. Using characteristic-2 cancellation `u + u = 0` in `F = ZMod 2 × ZMod 2`, the
symmetry axioms `S₁`, `S₂`, involutivity `I`, and Matt F.'s equation `E` follow algebraically
(in `E`, the nested correction terms swap to `ε(u, w, t)` and `ε(u, v, t)`), while distinctness of
all six applications and failure of `(P)` at `(a, b, c, d, e)` hold by finite computation. -/

namespace OMA.RefutB44_mo_426245

open OMA.S_mo_426245

private lemma F_add_self (u : F) : u + u = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero u.1) (CharTwo.add_self_eq_zero u.2)

private lemma F_eq_of_add_eq_zero {u v : F} (h : u + v = 0) : u = v := by
  calc
    u = u + (v + v) := by rw [F_add_self, add_zero]
    _ = (u + v) + v := (add_assoc u v v).symm
    _ = v := by rw [h, zero_add]

private lemma o_S1 (x y z : A) : o x y z = o x z y := by
  apply Prod.ext
  · change x.1 + y.1 + z.1 = x.1 + z.1 + y.1
    abel
  · change (x.2 + y.2 + z.2 + if x.1 = y.1 ∧ y.1 = z.1 then η else 0) =
      (x.2 + z.2 + y.2 + if x.1 = z.1 ∧ z.1 = y.1 then η else 0)
    have hiff : (x.1 = y.1 ∧ y.1 = z.1) ↔ (x.1 = z.1 ∧ z.1 = y.1) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.trans h2, h2.symm⟩
    rw [if_congr hiff rfl rfl]
    abel

private lemma o_S2 (x y z : A) : o x y z = o y z x := by
  apply Prod.ext
  · change x.1 + y.1 + z.1 = y.1 + z.1 + x.1
    abel
  · change (x.2 + y.2 + z.2 + if x.1 = y.1 ∧ y.1 = z.1 then η else 0) =
      (y.2 + z.2 + x.2 + if y.1 = z.1 ∧ z.1 = x.1 then η else 0)
    have hiff : (x.1 = y.1 ∧ y.1 = z.1) ↔ (y.1 = z.1 ∧ z.1 = x.1) := by
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨h2, (h1.trans h2).symm⟩
      · exact ⟨(h1.trans h2).symm, h1⟩
    rw [if_congr hiff rfl rfl]
    abel

private lemma o_I (x y z : A) : o (o x y z) y z = x := by
  apply Prod.ext
  · change (x.1 + y.1 + z.1) + y.1 + z.1 = x.1
    have h : (x.1 + y.1 + z.1) + y.1 + z.1 = x.1 + (y.1 + y.1) + (z.1 + z.1) := by abel
    rw [h, F_add_self y.1, F_add_self z.1, add_zero, add_zero]
  · change ((x.2 + y.2 + z.2 + if x.1 = y.1 ∧ y.1 = z.1 then η else 0) + y.2 + z.2 +
        if x.1 + y.1 + z.1 = y.1 ∧ y.1 = z.1 then η else 0) = x.2
    have hiff : (x.1 + y.1 + z.1 = y.1 ∧ y.1 = z.1) ↔ (x.1 = y.1 ∧ y.1 = z.1) := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h2, add_assoc, F_add_self, add_zero] at h1
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rw [← h2, add_assoc, F_add_self, add_zero]
        exact h1
    rw [if_congr hiff rfl rfl]
    set e := if x.1 = y.1 ∧ y.1 = z.1 then η else 0
    have h : (x.2 + y.2 + z.2 + e) + y.2 + z.2 + e =
        x.2 + (y.2 + y.2) + (z.2 + z.2) + (e + e) := by abel
    rw [h, F_add_self y.2, F_add_self z.2, F_add_self e, add_zero, add_zero, add_zero]

private lemma o_E (x y z w : A) :
    o (o x y z) (o x y w) y = o (o x y z) (o x z w) z := by
  apply Prod.ext
  · change (x.1 + y.1 + z.1) + (x.1 + y.1 + w.1) + y.1 =
      (x.1 + y.1 + z.1) + (x.1 + z.1 + w.1) + z.1
    have hL : (x.1 + y.1 + z.1) + (x.1 + y.1 + w.1) + y.1 =
        (x.1 + x.1) + (y.1 + y.1) + (y.1 + z.1 + w.1) := by abel
    have hR : (x.1 + y.1 + z.1) + (x.1 + z.1 + w.1) + z.1 =
        (x.1 + x.1) + (z.1 + z.1) + (y.1 + z.1 + w.1) := by abel
    rw [hL, hR, F_add_self x.1, F_add_self y.1, F_add_self z.1]
  · change ((x.2 + y.2 + z.2 + if x.1 = y.1 ∧ y.1 = z.1 then η else 0) +
        (x.2 + y.2 + w.2 + if x.1 = y.1 ∧ y.1 = w.1 then η else 0) + y.2 +
        if x.1 + y.1 + z.1 = x.1 + y.1 + w.1 ∧ x.1 + y.1 + w.1 = y.1 then η else 0) =
      ((x.2 + y.2 + z.2 + if x.1 = y.1 ∧ y.1 = z.1 then η else 0) +
        (x.2 + z.2 + w.2 + if x.1 = z.1 ∧ z.1 = w.1 then η else 0) + z.2 +
        if x.1 + y.1 + z.1 = x.1 + z.1 + w.1 ∧ x.1 + z.1 + w.1 = z.1 then η else 0)
    have hiffL :
        (x.1 + y.1 + z.1 = x.1 + y.1 + w.1 ∧ x.1 + y.1 + w.1 = y.1) ↔
          (x.1 = z.1 ∧ z.1 = w.1) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hzw : z.1 = w.1 := add_left_cancel h1
        have hxw0 : x.1 + w.1 = 0 := by
          have h2' : (x.1 + w.1) + y.1 = 0 + y.1 := by
            rw [zero_add]
            calc
              (x.1 + w.1) + y.1 = x.1 + y.1 + w.1 := by abel
              _ = y.1 := h2
          exact add_right_cancel h2'
        have hxw : x.1 = w.1 := F_eq_of_add_eq_zero hxw0
        exact ⟨hxw.trans hzw.symm, hzw⟩
      · rintro ⟨h1, h2⟩
        have hxw : x.1 = w.1 := h1.trans h2
        refine ⟨by rw [h2], ?_⟩
        calc
          x.1 + y.1 + w.1 = (w.1 + w.1) + y.1 := by rw [hxw]; abel
          _ = y.1 := by rw [F_add_self, zero_add]
    have hiffR :
        (x.1 + y.1 + z.1 = x.1 + z.1 + w.1 ∧ x.1 + z.1 + w.1 = z.1) ↔
          (x.1 = y.1 ∧ y.1 = w.1) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hyw : y.1 = w.1 := by
          have h1' : (x.1 + z.1) + y.1 = (x.1 + z.1) + w.1 := by
            calc
              (x.1 + z.1) + y.1 = x.1 + y.1 + z.1 := by abel
              _ = x.1 + z.1 + w.1 := h1
          exact add_left_cancel h1'
        have hxw0 : x.1 + w.1 = 0 := by
          have h2' : (x.1 + w.1) + z.1 = 0 + z.1 := by
            rw [zero_add]
            calc
              (x.1 + w.1) + z.1 = x.1 + z.1 + w.1 := by abel
              _ = z.1 := h2
          exact add_right_cancel h2'
        have hxw : x.1 = w.1 := F_eq_of_add_eq_zero hxw0
        exact ⟨hxw.trans hyw.symm, hyw⟩
      · rintro ⟨h1, h2⟩
        have hxw : x.1 = w.1 := h1.trans h2
        refine ⟨by rw [h2]; abel, ?_⟩
        calc
          x.1 + z.1 + w.1 = (w.1 + w.1) + z.1 := by rw [hxw]; abel
          _ = z.1 := by rw [F_add_self, zero_add]
    rw [if_congr hiffL rfl rfl, if_congr hiffR rfl rfl]
    set e1 := if x.1 = y.1 ∧ y.1 = z.1 then η else 0
    set e2 := if x.1 = y.1 ∧ y.1 = w.1 then η else 0
    set e3 := if x.1 = z.1 ∧ z.1 = w.1 then η else 0
    have hL : (x.2 + y.2 + z.2 + e1) + (x.2 + y.2 + w.2 + e2) + y.2 + e3 =
        (x.2 + x.2) + (y.2 + y.2) + (y.2 + z.2 + w.2 + e1 + e2 + e3) := by abel
    have hR : (x.2 + y.2 + z.2 + e1) + (x.2 + z.2 + w.2 + e3) + z.2 + e2 =
        (x.2 + x.2) + (z.2 + z.2) + (y.2 + z.2 + w.2 + e1 + e2 + e3) := by abel
    rw [hL, hR, F_add_self x.2, F_add_self y.2, F_add_self z.2]

private lemma counterexample_P :
    let d' := o a b d
    let e' := o a b e
    let c' := o e e' c
    let c'' := o d d' c'
    let h := o a c c''
    Distinct3 a b d ∧ Distinct3 a b e ∧ Distinct3 e e' c ∧ Distinct3 d d' c' ∧
      Distinct3 a c c'' ∧ Distinct3 a b h ∧ o a b h ≠ a := by
  have hd' : o a b d = ((0, 0), (1, 0)) := by decide
  have he' : o a b e = ((1, 0), (1, 0)) := by decide
  have hc' : o e (o a b e) c = ((0, 1), (1, 0)) := by rw [he']; decide
  have hc'' : o d (o a b d) (o e (o a b e) c) = ((0, 1), (0, 1)) := by rw [hd', hc']; decide
  have hh : o a c (o d (o a b d) (o e (o a b e) c)) = ((0, 0), (0, 1)) := by rw [hc'']; decide
  have hlast : o a b ((0, 0), (0, 1)) = ((0, 0), (1, 0)) := by decide
  dsimp only [Distinct3]
  rw [hh, hc'', hc', hd', he', hlast]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    decide

private lemma orthocenter_countermodel :
    (∀ x y z : A, o x y z = o x z y) ∧ (∀ x y z : A, o x y z = o y z x) ∧
      (∀ x y z : A, o (o x y z) y z = x) ∧
      (∀ x y z w : A, o (o x y z) (o x y w) y = o (o x y z) (o x z w) z) ∧
      (let d' := o a b d
       let e' := o a b e
       let c' := o e e' c
       let c'' := o d d' c'
       let h := o a c c''
       Distinct3 a b d ∧ Distinct3 a b e ∧ Distinct3 e e' c ∧ Distinct3 d d' c' ∧
         Distinct3 a c c'' ∧ Distinct3 a b h ∧ o a b h ≠ a) :=
  ⟨o_S1, o_S2, o_I, o_E, counterexample_P⟩

end OMA.RefutB44_mo_426245

theorem OMA.solution : type_of% @OMA.S_mo_426245.main :=
  OMA.RefutB44_mo_426245.orthocenter_countermodel
