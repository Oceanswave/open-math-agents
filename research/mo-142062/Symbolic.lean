import OMAReductions.R_mo_142062_R1
import Mathlib

/-!
# Deciding finite dihedral separation

Given two signed words on any finite alphabet, `separated` computes whether a
homomorphism to some finite dihedral group kills the first word and preserves
a nonidentity image of the second. The algorithm checks finitely many choices
of generator reflection parities and bounded integer span tests. A separating
group, when one exists, can be chosen with at most
`2 * (1 + |r| + |w| + 2 * |r| * |w|)` elements.
The imported reduction is from lefttosolve2/open-math-agents PR 183893.
-/

namespace SymbolicDihedral
open Finset OMA.R_mo_142062_R1

/-- In the normal form s^b r^v, b records reflection and v the signed shift. -/
def element (b : Bool) (v : ℤ) : DihedralGroup 0 :=
  if b then DihedralGroup.sr v else DihedralGroup.r v

def direction (b : Bool) : ℤ := if b then -1 else 1

theorem element_mul (p q : Bool) (a b : ℤ) :
    element p a * element q b = element (p ^^ q) (direction q * a + b) := by
  cases p <;> cases q <;> simp [element, direction] <;> first | rfl | (exact congrArg (DihedralGroup.sr (n := 0)) (show b - a = -a + b by ring)) | (exact congrArg (DihedralGroup.r (n := 0)) (show b - a = -a + b by ring))

theorem element_inv (p : Bool) (a : ℤ) :
    (element p a)⁻¹ = element p (-direction p * a) := by
  cases p <;> simp [element,direction] <;> rfl

def parity {n : ℕ} (p : Fin n → Bool) (w : List (Fin n × Bool)) : Bool :=
  w.foldr (fun a b ↦ p a.1 ^^ b) false

def letterWeight {n : ℕ} (p : Fin n → Bool) (a : Fin n × Bool) : ℤ :=
  if a.2 then 1 else -direction (p a.1)

def coefficient {n : ℕ} (p : Fin n → Bool) : List (Fin n × Bool) → Fin n → ℤ
  | [], _ => 0
  | a::w, i => (if a.1=i then direction (parity p w)*letterWeight p a else 0) + coefficient p w i

theorem eval_formula {n : ℕ} (p : Fin n → Bool) (v : Fin n → ℤ) (w : List (Fin n × Bool)) :
    FreeGroup.lift (fun i ↦ element (p i) (v i)) (FreeGroup.mk w) =
      element (parity p w) (∑ i, coefficient p w i * v i) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp [parity,coefficient,element]; rfl
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [ih]
    have letter : (cond a.2 (element (p a.1) (v a.1)) (element (p a.1) (v a.1))⁻¹) =
        element (p a.1) (letterWeight p a * v a.1) := by
      cases ha : a.2 <;> simp [ha,letterWeight,element_inv]
    rw [letter,element_mul]
    congr 1
    simp [coefficient,add_mul,Finset.sum_add_distrib,ite_mul,mul_assoc]

theorem coefficient_bound {n : ℕ} (p : Fin n → Bool) (w : List (Fin n × Bool)) (i : Fin n) :
    (coefficient p w i).natAbs ≤ w.length := by
  induction w with
  | nil => simp [coefficient]
  | cons a w ih =>
    simp only [coefficient,List.length_cons]
    apply (Int.natAbs_add_le ..).trans
    have one : (if a.1=i then direction (parity p w)*letterWeight p a else 0).natAbs ≤ 1 := by
      by_cases h : a.1=i <;> simp [h,direction,letterWeight] <;> (split_ifs <;> decide)
    omega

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

/-- A failed integral span test is detected by a single bounded modulus. -/
theorem bounded_linear_witness {n L K : ℕ} (R W : Fin n → ℤ)
    (hr : ∀ i, (R i).natAbs ≤ L) (hw : ∀ i, (W i).natAbs ≤ K)
    (mismatch : ¬ ∃ z : ℤ, ∀ i, W i = z * R i) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 1+L+K+2*L*K ∧ ∃ v : Fin n → ℤ,
      (m:ℤ) ∣ ∑ i, R i*v i ∧ ¬ (m:ℤ) ∣ ∑ i, W i*v i := by
  by_cases hd : ∀ i, R i ∣ W i
  · by_cases zero : ∀ i, R i = 0
    · exact False.elim (mismatch ⟨0,fun i ↦ by
        have h := hd i
        rw [zero i,zero_dvd_iff] at h
        simpa using h⟩)
    push Not at zero
    obtain ⟨i,hi⟩ := zero
    obtain ⟨z,hz⟩ := hd i
    have different : ¬ ∀ j, W j = z * R j := fun h ↦ mismatch ⟨z,h⟩
    push Not at different
    obtain ⟨j,hj⟩ := different
    let v := fun k : Fin n ↦ (if k=j then R i else 0) - (if k=i then R j else 0)
    have value (T : Fin n → ℤ) : ∑ k, T k * v k = T j * R i - T i * R j := by
      simp [v,mul_sub,Finset.sum_sub_distrib,mul_ite]
    have sr : ∑ k, R k*v k = 0 := by rw [value]; ring
    have sw : ∑ k, W k*v k ≠ 0 := by
      rw [value,hz]
      intro eq
      apply hj
      exact mul_left_cancel₀ hi (by linear_combination eq)
    obtain ⟨m,hm,hle,mr,mw⟩ := modulus_of_not_dvd 0 _ ((zero_dvd_iff).not.mpr sw)
    have term (a b : Fin n) : (W a * R b).natAbs ≤ K*L := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hw a) (hr b)
    have mag : (∑ k, W k*v k).natAbs ≤ 2*L*K := by
      rw [value,sub_eq_add_neg]
      refine (Int.natAbs_add_le ..).trans ?_
      rw [Int.natAbs_neg]
      nlinarith [term j i,term i j]
    exact ⟨m,hm,by simp only [Int.natAbs_zero,zero_le,Nat.max_eq_right] at hle; omega,v,sr ▸ mr,mw⟩
  · push Not at hd
    obtain ⟨i,hi⟩ := hd
    obtain ⟨m,hm,hle,mr,mw⟩ := modulus_of_not_dvd _ _ hi
    refine ⟨m,hm,by have := hr i; have := hw i; omega,fun j ↦ if j=i then 1 else 0,?_,?_⟩
    · simpa [mul_ite] using mr
    · simpa [mul_ite] using mw

def Separates {n : ℕ} (r w : List (Fin n × Bool)) (m : ℕ) : Prop :=
  ∃ φ : FreeGroup (Fin n) →* DihedralGroup m, φ (FreeGroup.mk r) = 1 ∧ φ (FreeGroup.mk w) ≠ 1

def MaskWitness {n : ℕ} (r w : List (Fin n × Bool)) (p : Fin n → Bool) : Prop :=
  parity p r = false ∧ (parity p w = true ∨
    ¬ ∃ z : ℤ, ∀ i, coefficient p w i = z * coefficient p r i)

theorem mask_of_separator {n : ℕ} (r w : List (Fin n × Bool)) (h : ∃ m, 0 < m ∧ Separates r w m) :
    ∃ p, MaskWitness r w p := by
  obtain ⟨ψ,a,ra,word⟩ := (finite_dihedral_iff r w).mp h
  have repr (i : Fin n) : ∃ (p : Bool) (v : ℤ), element p v = ψ (FreeGroup.of i) := by
    cases ψ (FreeGroup.of i) with
    | r x => exact ⟨false,x,rfl⟩
    | sr x => exact ⟨true,x,rfl⟩
  choose p v repr using repr
  have rep : FreeGroup.lift (fun i ↦ element (p i) (v i)) = ψ := by
    apply FreeGroup.ext_hom
    simpa using repr
  have ev (s : List (Fin n × Bool)) := eval_formula p v s
  simp only [rep] at ev
  rw [ev r] at ra
  have pr : parity p r = false := by
    cases h : parity p r
    · rfl
    · simp [element,h] at ra
  have ar : ∑ i, coefficient p r i * v i = a := by
    rw [pr] at ra
    exact @DihedralGroup.r.inj 0 _ _ ra
  refine ⟨p,pr,?_⟩
  cases pw : parity p w
  · right
    rintro ⟨z,hz⟩
    rcases word with ⟨b,hb⟩ | ⟨b,hb,bad⟩
    · rw [ev w] at hb
      simp [element,pw] at hb
    · rw [ev w] at hb
      have bw : ∑ i, coefficient p w i * v i = b := by
        rw [pw] at hb
        exact @DihedralGroup.r.inj 0 _ _ hb
      apply bad
      refine ⟨z,?_⟩
      rw [← bw,← ar]
      simp only [hz,mul_assoc,← Finset.mul_sum]
      exact mul_comm _ _
  · exact Or.inl rfl

theorem separator_of_mask {n : ℕ} (r w : List (Fin n × Bool)) (p : Fin n → Bool)
    (h : MaskWitness r w p) :
    ∃ m, 0 < m ∧ m ≤ 1+r.length+w.length+2*r.length*w.length ∧ Separates r w m := by
  obtain ⟨pr,pw | bad⟩ := h
  · obtain ⟨π,hπ,_⟩ := dihedral_projection 1
    let ψ := FreeGroup.lift (fun i ↦ element (p i) (0:ℤ))
    have ev (s : List (Fin n × Bool)) : ψ (FreeGroup.mk s) = element (parity p s) (∑ i, coefficient p s i * 0) := eval_formula p (fun _ ↦ 0) s
    refine ⟨1,by decide,by omega,π.comp ψ,?_,?_⟩
    · simp only [MonoidHom.comp_apply,ev,pr,element,Bool.false_eq_true,if_false,
        mul_zero,Finset.sum_const_zero,(hπ 0).1,Int.cast_zero,DihedralGroup.r_zero]
    · rw [MonoidHom.comp_apply]
      simp only [ev,pw,element,if_true,mul_zero,Finset.sum_const_zero,(hπ 0).2,
        DihedralGroup.one_def]
      intro impossible
      contradiction
  · obtain ⟨m,hm,hle,v,hr,hw⟩ := bounded_linear_witness _ _ (coefficient_bound p r) (coefficient_bound p w) bad
    obtain ⟨π,hπ,_⟩ := dihedral_projection m
    let ψ := FreeGroup.lift (fun i ↦ element (p i) (v i))
    have ev (s : List (Fin n × Bool)) : ψ (FreeGroup.mk s) = element (parity p s) (∑ i, coefficient p s i * v i) := eval_formula p v s
    refine ⟨m,hm,hle,π.comp ψ,?_,?_⟩
    · simp only [MonoidHom.comp_apply,ev,pr,element,Bool.false_eq_true,if_false,
        (hπ _).1,DihedralGroup.one_def,DihedralGroup.r.injEq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
    · cases pw : parity p w
      · simp only [MonoidHom.comp_apply,ev,pw,element,Bool.false_eq_true,if_false,
          (hπ _).1,DihedralGroup.one_def]
        exact fun zero ↦ hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (DihedralGroup.r.inj zero))
      · simp only [MonoidHom.comp_apply,ev,pw,element,if_true,(hπ _).2,DihedralGroup.one_def]
        intro impossible
        contradiction

/-- Every pair of words separable in any finite dihedral group is separable
in one of order at most twice the displayed bound on the rotation modulus. -/
theorem finite_dihedral_bound {n : ℕ} (r w : List (Fin n × Bool)) :
    (∃ m, 0 < m ∧ Separates r w m) ↔
    ∃ m, 0 < m ∧ m ≤ 1+r.length+w.length+2*r.length*w.length ∧ Separates r w m := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := mask_of_separator r w h
    exact separator_of_mask r w p hp
  · rintro ⟨m,hm,_,h⟩
    exact ⟨m,hm,h⟩

/-- A nonzero relator coefficient bounds the absolute value of any multiplier.
If all relator coefficients vanish, zero is a sufficient multiplier. -/
theorem bounded_span {n K : ℕ} (R W : Fin n → ℤ) (hw : ∀ i, (W i).natAbs ≤ K) :
    (∃ z : ℤ, ∀ i, W i = z * R i) ↔
    ∃ k : Fin (K+1), (∀ i, W i = (k.val:ℤ)*R i) ∨ (∀ i, W i = -(k.val:ℤ)*R i) := by
  constructor
  · rintro ⟨z,hz⟩
    by_cases zero : ∀ i, R i = 0
    · exact ⟨0,Or.inl (by intro i; simp [hz i,zero i])⟩
    push Not at zero
    obtain ⟨i,hi⟩ := zero
    have bound := hw i
    rw [hz i,Int.natAbs_mul] at bound
    have pos := Int.natAbs_pos.mpr hi
    have le : z.natAbs ≤ K := le_trans (Nat.le_mul_of_pos_right _ pos) bound
    refine ⟨⟨z.natAbs,by omega⟩,?_⟩
    rcases Int.natAbs_eq z with eq | eq
    · exact Or.inl (by simpa only [← eq] using hz)
    · exact Or.inr (by simpa only [← eq] using hz)
  · rintro ⟨k,h|h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

/-- Executable uniform decision over the reflection masks of all generators. -/
def separated {n : ℕ} (r w : List (Fin n × Bool)) : Bool :=
  decide (∃ p : Fin n → Bool, parity p r = false ∧ (parity p w = true ∨
    ¬ ∃ k : Fin (w.length+1),
      (∀ i, coefficient p w i = (k.val:ℤ) * coefficient p r i) ∨
      (∀ i, coefficient p w i = -(k.val:ℤ) * coefficient p r i)))

theorem separated_correct {n : ℕ} (r w : List (Fin n × Bool)) :
    separated r w = true ↔ ∃ m, 0 < m ∧ Separates r w m := by
  unfold separated
  rw [decide_eq_true_eq]
  simp_rw [← bounded_span _ _ (coefficient_bound _ w)]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨m,hm,_,sep⟩ := separator_of_mask r w p h
    exact ⟨m,hm,sep⟩
  · exact mask_of_separator r w

end SymbolicDihedral
