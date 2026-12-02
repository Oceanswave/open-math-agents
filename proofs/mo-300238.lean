import OMAStatements.S_mo_300238

-- Credit: @Oceanswave

/-!
# Counterexample to two-generator alternating matrix representation over `ZMod (p * q)`

We disprove MathOverflow 300238 (`OMA.S_mo_300238.main`) by taking `p = 2`, `q = 3`, `n = 1`
(identifying `1 × 1` matrices over `ZMod 6` with `ZMod 6` via the `(0, 0)`-entry monoid
homomorphism; the same obstruction holds for every `n ≥ 1` via the determinant homomorphism).
In `ZMod 6`, every invertible element is self-inverse and satisfies `a ^ 3 = a`, so any
five-factor alternating word in `s` and `t` collapses to `s ^ k * t ^ l`. Representing `5` forces
`s = 5` or `t = 5`; representing `2` then forces the other generator to be `2` or `4`, making it
impossible to represent `3`.
-/

namespace OMA.P_mo_300238

open OMA.S_mo_300238

def entry00 : Matrix (Fin 1) (Fin 1) (ZMod 6) →* ZMod 6 where
  toFun M := M 0 0
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_apply]

lemma isIntegerPower_map {M N : Type} [Monoid M] [Monoid N] (f : M →* N) {a v : M}
    (h : IsIntegerPower a v) : IsIntegerPower (f a) (f v) := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hab, hba, k, rfl⟩
  · exact Or.inl ⟨k, map_pow f a k⟩
  · exact Or.inr ⟨f b, by rw [← map_mul, hab, map_one], by rw [← map_mul, hba, map_one],
      k, map_pow f b k⟩

lemma hasRepresentation_map {M N : Type} [Monoid M] [Monoid N] (f : M →* N) {s t x : M}
    (h : HasRepresentation s t x) : HasRepresentation (f s) (f t) (f x) := by
  rcases h with ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, rfl⟩
  exact ⟨f s₁, f t₁, f s₂, f t₂, f s₃,
    isIntegerPower_map f hs₁, isIntegerPower_map f ht₁, isIntegerPower_map f hs₂,
    isIntegerPower_map f ht₂, isIntegerPower_map f hs₃, by simp [map_mul]⟩

lemma pow_three_eq : ∀ a : ZMod 6, a ^ 3 = a := by decide

lemma inv_eq_self : ∀ a b : ZMod 6, a * b = 1 → b = a := by decide

lemma mul_eq_five : ∀ u v : ZMod 6, (5 : ZMod 6) = u * v → u = 5 ∨ v = 5 := by decide

lemma mem_three_eq_five : ∀ a u : ZMod 6,
    (u = 1 ∨ u = a ∨ u = a ^ 2) → u = 5 → a = 5 := by decide

lemma two_forces : ∀ u t v : ZMod 6,
    (u = 1 ∨ u = 5) → (v = 1 ∨ v = t ∨ v = t ^ 2) → (2 : ZMod 6) = u * v →
      t = 2 ∨ t = 4 := by decide

lemma three_impossible : ∀ u t v : ZMod 6,
    (u = 1 ∨ u = 5) → (t = 2 ∨ t = 4) → (v = 1 ∨ v = t ∨ v = t ^ 2) →
      (3 : ZMod 6) ≠ u * v := by decide

lemma pow_mem_three (a : ZMod 6) : ∀ k : ℕ, a ^ k = 1 ∨ a ^ k = a ∨ a ^ k = a ^ 2
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases pow_mem_three a k with h | h | h
    · exact Or.inr (Or.inl (by rw [pow_succ, h, one_mul]))
    · exact Or.inr (Or.inr (by rw [pow_succ, h, sq]))
    · exact Or.inr (Or.inl (by rw [pow_succ, h, ← pow_succ, pow_three_eq]))

lemma five_pow_mem (k : ℕ) : (5 : ZMod 6) ^ k = 1 ∨ (5 : ZMod 6) ^ k = 5 := by
  rcases pow_mem_three (5 : ZMod 6) k with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (h.trans (by decide))

lemma isIntegerPower_eq_pow (a v : ZMod 6) (h : IsIntegerPower a v) : ∃ k : ℕ, v = a ^ k := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hab, -, k, rfl⟩
  · exact ⟨k, rfl⟩
  · exact ⟨k, by rw [inv_eq_self a b hab]⟩

lemma hasRepresentation_zmod6 {s t x : ZMod 6} (h : HasRepresentation s t x) :
    ∃ k l : ℕ, x = s ^ k * t ^ l := by
  rcases h with ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, rfl⟩
  rcases isIntegerPower_eq_pow s s₁ hs₁ with ⟨a₁, rfl⟩
  rcases isIntegerPower_eq_pow t t₁ ht₁ with ⟨b₁, rfl⟩
  rcases isIntegerPower_eq_pow s s₂ hs₂ with ⟨a₂, rfl⟩
  rcases isIntegerPower_eq_pow t t₂ ht₂ with ⟨b₂, rfl⟩
  rcases isIntegerPower_eq_pow s s₃ hs₃ with ⟨a₃, rfl⟩
  refine ⟨a₁ + a₂ + a₃, b₁ + b₂, ?_⟩
  simp only [pow_add]
  ring

lemma not_all_mul_pow_five (t : ZMod 6)
    (h : ∀ x : ZMod 6, ∃ k l : ℕ, x = (5 : ZMod 6) ^ k * t ^ l) : False := by
  rcases h 2 with ⟨k2, l2, h2⟩
  have ht : t = 2 ∨ t = 4 :=
    two_forces ((5 : ZMod 6) ^ k2) t (t ^ l2) (five_pow_mem k2) (pow_mem_three t l2) h2
  rcases h 3 with ⟨k3, l3, h3⟩
  exact three_impossible ((5 : ZMod 6) ^ k3) t (t ^ l3)
    (five_pow_mem k3) ht (pow_mem_three t l3) h3

end OMA.P_mo_300238

open OMA.S_mo_300238 OMA.P_mo_300238 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro H
  rcases H 2 3 1 Nat.prime_two Nat.prime_three Nat.one_pos with ⟨S, T, hrep⟩
  have hall : ∀ x : ZMod 6, ∃ k l : ℕ, x = entry00 S ^ k * entry00 T ^ l := fun x =>
    hasRepresentation_zmod6 (hasRepresentation_map entry00 (hrep (Matrix.of fun _ _ => x)))
  rcases hall 5 with ⟨k5, l5, h5⟩
  have hfive : entry00 S = 5 ∨ entry00 T = 5 := by
    rcases mul_eq_five (entry00 S ^ k5) (entry00 T ^ l5) h5 with hs5 | ht5
    · exact Or.inl (mem_three_eq_five (entry00 S) _ (pow_mem_three _ k5) hs5)
    · exact Or.inr (mem_three_eq_five (entry00 T) _ (pow_mem_three _ l5) ht5)
  rcases hfive with hs | ht
  · rw [hs] at hall
    exact not_all_mul_pow_five (entry00 T) hall
  · rw [ht] at hall
    exact not_all_mul_pow_five (entry00 S) fun x =>
      let ⟨k, l, hx⟩ := hall x
      ⟨l, k, by rw [hx, mul_comm]⟩
