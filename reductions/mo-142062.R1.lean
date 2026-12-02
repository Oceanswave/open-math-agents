import OMAStatements.S_mo_142062
import Mathlib

/-! The uniform word problem for the maximal residually finite quotient of
a one-relator presentation reduces to an effective bound on the order of a
finite separating group and a bounded permutation test. The bound has just
one input, the alphabet size plus the two word lengths. A finite group of
order k acts faithfully on k points, so no multiplication-table limit or
bound on the order of its ambient symmetric group is needed. -/

namespace OMA.R_mo_142062_R1
open OMA.S_mo_142062

/-- A finite computation: test all generator permutations on at most B
points, accepting precisely when every assignment satisfying the relator
also satisfies the test word. -/
def H1 : Prop :=
  ∃ test : ℕ → (ℕ × List (ℕ × Bool) × List (ℕ × Bool)) → Bool,
    Computable₂ test ∧ ∀ (B n : ℕ) (r w : List (Fin n × Bool)),
    test B (n, encodeWord r, encodeWord w) = true ↔
    ∀ k ≤ B, ∀ φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k),
      φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1

/-- Effective finite-separation growth for one-relator presentations,
uniform in the presentation as well as the test word. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (r w : List (Fin n × Bool)),
    ¬ TrivialInRFQuotient r w →
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q),
      Fintype.card Q ≤ B (n+r.length+w.length) ∧
      ∃ φ : FreeGroup (Fin n) →* Q,
        φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1

/-- Transport the left regular action to the standard set of k points. -/
theorem permutation_witness {n : ℕ} {r w : List (Fin n × Bool)}
    {Q : Type} [Group Q] [Fintype Q] (φ : FreeGroup (Fin n) →* Q)
    (hr : φ (FreeGroup.mk r) = 1) (hw : φ (FreeGroup.mk w) ≠ 1) :
    ∃ ψ : FreeGroup (Fin n) →* Equiv.Perm (Fin (Fintype.card Q)),
      ψ (FreeGroup.mk r) = 1 ∧ ψ (FreeGroup.mk w) ≠ 1 := by
  let e := (Fintype.equivFin Q).permCongrHom
  let ι := e.toMonoidHom.comp (MulAction.toPermHom Q Q)
  have inj : Function.Injective ι :=
    e.injective.comp (MulAction.toPerm_injective (α := Q) (β := Q))
  refine ⟨ι.comp φ, by simp [hr], fun h ↦ hw (inj ?_)⟩
  rw [map_one]
  exact h

private theorem modulus_of_not_dvd (a b : ℤ) (h : ¬ a ∣ b) :
    ∃ m : ℕ, 0 < m ∧ m ≤ max a.natAbs (b.natAbs+1) ∧ (m : ℤ) ∣ a ∧ ¬ (m : ℤ) ∣ b := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by simpa using h
    refine ⟨b.natAbs+1,by omega,le_max_right _ _,dvd_zero _,?_⟩
    intro hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp hd)
    omega
  · exact ⟨a.natAbs,Int.natAbs_pos.mpr ha,le_max_left _ _,Int.natAbs_dvd.mpr dvd_rfl,
      fun hd ↦ h (Int.natAbs_dvd.mp hd)⟩

/-- Any integral character for which the relator exponent does not divide
the word exponent gives a finite cyclic witness of explicitly bounded order. -/
theorem cyclic_witness {n : ℕ} (g : FreeGroup (Fin n) →* Multiplicative ℤ)
    (r w : List (Fin n × Bool))
    (bad : ¬ (g (FreeGroup.mk r)).toAdd ∣ (g (FreeGroup.mk w)).toAdd) :
    ∃ m : ℕ, 0 < m ∧ m ≤ max (g (FreeGroup.mk r)).toAdd.natAbs
      ((g (FreeGroup.mk w)).toAdd.natAbs+1) ∧
      ∃ φ : FreeGroup (Fin n) →* Multiplicative (ZMod m),
        φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1 := by
  obtain ⟨m,hm,hle,hr,hw⟩ := modulus_of_not_dvd _ _ bad
  let φ := (Int.castAddHom (ZMod m)).toMultiplicative.comp g
  refine ⟨m,hm,hle,φ,?_,?_⟩
  · change (((g (FreeGroup.mk r)).toAdd : ℤ) : ZMod m) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
  · change ¬ (((g (FreeGroup.mk w)).toAdd : ℤ) : ZMod m) = 0
    exact fun h ↦ hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

/-- For a one-generator presentation the exact finite-quotient word
problem is ordinary integer divisibility, including the zero relator. -/
theorem rank_one_iff (r w : List (Fin 1 × Bool)) :
    TrivialInRFQuotient r w ↔
    (FreeGroup.mulEquivIntOfUnique (FreeGroup.mk r)).toAdd ∣
      (FreeGroup.mulEquivIntOfUnique (FreeGroup.mk w)).toAdd := by
  let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  constructor
  · intro h
    by_contra bad
    obtain ⟨m,hm,_,φ,hr,hw⟩ := cyclic_witness e.toMonoidHom r w bad
    let : NeZero m := ⟨hm.ne'⟩
    exact hw (h _ φ hr)
  · rintro ⟨k,hk⟩ Q _ _ φ hr
    have eq : FreeGroup.mk w = FreeGroup.mk r ^ k := by
      apply e.injective
      rw [map_zpow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow,zsmul_eq_mul,mul_comm]
      exact hk
    rw [eq,map_zpow,hr,one_zpow]

theorem exponent_le_length (w : List (Fin 1 × Bool)) :
    (FreeGroup.mulEquivIntOfUnique (FreeGroup.mk w)).toAdd.natAbs ≤ w.length := by
  change (FreeGroup.sum (FreeGroup.map (fun _ : Fin 1 ↦ (1 : ℤ)) (FreeGroup.mk w))).natAbs ≤ _
  rw [FreeGroup.map.mk,FreeGroup.sum_mk,List.map_map]
  induction w with
  | nil => decide
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    apply (Int.natAbs_add_le ..).trans
    obtain ⟨i,b⟩ := a
    cases b <;> simpa [Function.comp_def,Nat.add_comm] using ih

/-- The effective finite-separation bound in the second step holds in
rank one with the concrete linear bound B(N) = N. -/
theorem rank_one_effective (r w : List (Fin 1 × Bool)) (h : ¬ TrivialInRFQuotient r w) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q), Fintype.card Q ≤ 1+r.length+w.length ∧
      ∃ φ : FreeGroup (Fin 1) →* Q, φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1 := by
  obtain ⟨m,hm,hle,φ,hr,hw⟩ := cyclic_witness FreeGroup.mulEquivIntOfUnique.toMonoidHom
    r w (fun hd ↦ h ((rank_one_iff r w).mpr hd))
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨Multiplicative (ZMod m),inferInstance,inferInstance,?_,φ,hr,hw⟩
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod m) ≃ ZMod m),ZMod.card]
  have hle' : m ≤ max (FreeGroup.mulEquivIntOfUnique (FreeGroup.mk r)).toAdd.natAbs
      ((FreeGroup.mulEquivIntOfUnique (FreeGroup.mk w)).toAdd.natAbs+1) := hle
  have := exponent_le_length r
  have := exponent_le_length w
  omega

/-- A character with generator weights of absolute value at most one has
word value bounded by the number of signed letters. -/
theorem character_length {n : ℕ} (weight : Fin n → ℤ) (small : ∀ i, (weight i).natAbs ≤ 1)
    (w : List (Fin n × Bool)) :
    ((FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (weight i)) (FreeGroup.mk w)).toAdd).natAbs ≤ w.length := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons,toAdd_mul,List.length_cons]
    apply (Int.natAbs_add_le ..).trans
    obtain ⟨i,b⟩ := a
    cases b <;> simpa [Nat.add_comm] using Nat.add_le_add (small i) ih

/-- Columns are signed exponent sums. If the word vector is not an integer
multiple of the relator vector, a finite cyclic group of polynomially
bounded order already separates them. -/
theorem abelian_separation {n : ℕ} (r w : List (Fin n × Bool)) :
    let χ := fun i : Fin n ↦ FreeGroup.lift
      (fun j : Fin n ↦ Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
    (¬ ∃ z : ℤ, ∀ i : Fin n,
      ((χ i) (FreeGroup.mk w)).toAdd = z * ((χ i) (FreeGroup.mk r)).toAdd) →
    ∃ m : ℕ, 0 < m ∧ m ≤ 1+r.length+w.length+2*r.length*w.length ∧
      ∃ φ : FreeGroup (Fin n) →* Multiplicative (ZMod m),
        φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1 := by
  intro χ mismatch
  let R := fun i ↦ (χ i (FreeGroup.mk r)).toAdd
  let W := fun i ↦ (χ i (FreeGroup.mk w)).toAdd
  have len (i : Fin n) (s : List (Fin n × Bool)) :
      (χ i (FreeGroup.mk s)).toAdd.natAbs ≤ s.length := by
    apply character_length
    intro j
    split <;> decide
  have coord (i : Fin n) (bad : ¬ R i ∣ W i) :
      ∃ m : ℕ, 0 < m ∧ m ≤ 1+r.length+w.length+2*r.length*w.length ∧
        ∃ φ : FreeGroup (Fin n) →* Multiplicative (ZMod m),
          φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1 := by
    obtain ⟨m,hm,hle,rest⟩ := cyclic_witness (χ i) r w bad
    exact ⟨m,hm,hle.trans (by have := len i r; have := len i w; omega),rest⟩
  by_cases hd : ∀ i, R i ∣ W i
  · by_cases zero : ∀ i, R i = 0
    · exact False.elim (mismatch ⟨0,fun i ↦ by
        have h := hd i
        rw [zero i,zero_dvd_iff] at h
        simpa [W] using h⟩)
    push Not at zero
    obtain ⟨i,hi⟩ := zero
    obtain ⟨z,hz⟩ := hd i
    have different : ¬ ∀ j, W j = z * R j := fun h ↦ mismatch ⟨z,h⟩
    push Not at different
    obtain ⟨j,hj⟩ := different
    let g := (χ j) ^ (R i) / (χ i) ^ (R j)
    have value (s : List (Fin n × Bool)) : (g (FreeGroup.mk s)).toAdd =
        R i * (χ j (FreeGroup.mk s)).toAdd - R j * (χ i (FreeGroup.mk s)).toAdd := by
      simp [g,toAdd_div,toAdd_zpow]
    have gr : (g (FreeGroup.mk r)).toAdd = 0 := by rw [value]; change R i * R j - R j * R i = 0; ring
    have gw : (g (FreeGroup.mk w)).toAdd = R i * W j - R j * W i := value w
    have gwne : (g (FreeGroup.mk w)).toAdd ≠ 0 := by
      rw [gw,hz]
      intro eq
      apply hj
      exact mul_left_cancel₀ hi (by linear_combination eq)
    obtain ⟨m,hm,hle,rest⟩ := cyclic_witness g r w (by rwa [gr,zero_dvd_iff])
    have term (a b : Fin n) : (R a * W b).natAbs ≤ r.length*w.length := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (len a r) (len b w)
    have mag : (g (FreeGroup.mk w)).toAdd.natAbs ≤ 2*r.length*w.length := by
      rw [gw,sub_eq_add_neg]
      refine (Int.natAbs_add_le ..).trans ?_
      rw [Int.natAbs_neg]
      nlinarith [term i j,term j i]
    rw [gr,Int.natAbs_zero] at hle
    exact ⟨m,hm,by omega,rest⟩
  · push Not at hd
    obtain ⟨i,bad⟩ := hd
    exact coord i bad

/-- Recover the image of a word in any abelian group from its signed
exponent sums and the images of the generators. -/
theorem abelian_evaluation {n : ℕ} {A : Type} [CommGroup A] (φ : FreeGroup (Fin n) →* A) :
    let χ := fun i : Fin n ↦ FreeGroup.lift
      (fun j : Fin n ↦ Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
    ∀ x : FreeGroup (Fin n), φ x = ∏ i : Fin n, (φ (FreeGroup.of i)) ^ ((χ i) x).toAdd := by
  intro χ
  let h : Fin n → (FreeGroup (Fin n) →* A) := fun i ↦ (zpowersHom A (φ (FreeGroup.of i))).comp (χ i)
  have eq : φ = ∏ i, h i := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.finsetProd_apply]
    have collapse (i : Fin n) : h i (FreeGroup.of j) = if j=i then φ (FreeGroup.of j) else 1 := by
      by_cases he : j=i
      · subst i
        simp [h,χ]
      · simp [h,χ,he]
    simp [collapse]
  intro x
  simpa [MonoidHom.finsetProd_apply,h] using DFunLike.congr_fun eq x

/-- The finite abelian quotient word problem has an exact exponent-vector
criterion in all ranks; if the condition fails, a cyclic group suffices. -/
theorem all_finite_abelian_iff {n : ℕ} (r w : List (Fin n × Bool)) :
    let χ := fun i : Fin n ↦ FreeGroup.lift
      (fun j : Fin n ↦ Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
    (∀ (Q : Type) [CommGroup Q] [Finite Q] (φ : FreeGroup (Fin n) →* Q),
      φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1) ↔
    ∃ z : ℤ, ∀ i : Fin n, ((χ i) (FreeGroup.mk w)).toAdd = z * ((χ i) (FreeGroup.mk r)).toAdd := by
  intro χ
  constructor
  · intro allQ
    by_contra bad
    obtain ⟨m,hm,_,φ,hr,hw⟩ := abelian_separation r w bad
    let : NeZero m := ⟨hm.ne'⟩
    exact hw (allQ _ φ hr)
  · rintro ⟨z,hz⟩ Q _ _ φ hr
    calc
      φ (FreeGroup.mk w) = ∏ i, φ (FreeGroup.of i) ^ ((χ i) (FreeGroup.mk w)).toAdd := abelian_evaluation φ _
      _ = ∏ i, (φ (FreeGroup.of i) ^ ((χ i) (FreeGroup.mk r)).toAdd)^z := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hz i,mul_comm,zpow_mul]
      _ = (φ (FreeGroup.mk r))^z := by rw [Finset.prod_zpow,← abelian_evaluation φ]
      _ = 1 := by rw [hr,one_zpow]

theorem main : H1 → H2 → type_of% @OMA.S_mo_142062.main := by
  rintro ⟨test,ct,ht⟩ ⟨B,cb,hB⟩
  let size := fun p : ℕ × List (ℕ × Bool) × List (ℕ × Bool) ↦
    p.1 + p.2.1.length + p.2.2.length
  have cs : Computable size := (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).to_comp
  refine ⟨fun p ↦ test (B (size p)) p, ct.comp (cb.comp cs) Computable.id, ?_⟩
  intro n r w
  have sz : size (n,encodeWord r,encodeWord w) = n+r.length+w.length := by simp [size,encodeWord]
  change test (B (size _)) _ = true ↔ _
  rw [sz, ht]
  constructor
  · intro hall
    by_contra h
    obtain ⟨Q, gQ, fQ, hcard, φ, hr, hw⟩ := hB n r w h
    obtain ⟨ψ, hψ, hwψ⟩ := permutation_witness φ hr hw
    exact hwψ (hall _ hcard ψ hψ)
  · intro h k _ φ hr
    exact h _ φ hr

end OMA.R_mo_142062_R1
