import OMAStatements.S_mo_177018
import Mathlib

-- Credit: @Oceanswave
open MeasureTheory OMA.S_mo_177018
open scoped BigOperators
namespace OMA.R_mo_177018_R1

private lemma stays (r : ℝ) : reflect r ∈ Set.Icc 0 1 := by
  have h₀ := Int.fract_nonneg (r / 2)
  have h₁ := Int.fract_lt_one (r / 2)
  constructor
  · unfold reflect
    exact sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  · unfold reflect
    linarith [abs_nonneg (2 * Int.fract (r / 2) - 1)]

private lemma diameter {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc 0 1) (hb : ∀ k, b k ∈ Set.Icc 0 1) :
    separation a b ≤ Real.sqrt d := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _k : Fin d, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have h := ha k
      have g := hb k
      have left : -1 ≤ a k - b k := by linarith [h.1,g.2]
      have right : a k - b k ≤ 1 := by linarith [h.2,g.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr left)]
    _ = _ := by simp

private lemma lonely {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {x v : Configuration n d} (visits : VisitsEveryConfiguration x v) (i : Fin n) :
    IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∀ j : Fin n, j ≠ i →
      r ≤ separation (position x v t i) (position x v t j)} (Real.sqrt d) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  constructor
  · rintro u ⟨t,_,ht⟩
    obtain ⟨j,hj⟩ := exists_ne i
    exact (ht j hj).trans (diameter _ _ (fun _ => stays _) (fun _ => stays _))
  · intro b hb
    by_contra! contra
    have sd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    obtain ⟨r,lo,hi⟩ := exists_between (show max 0 (b / Real.sqrt d) < 1 from
      max_lt (by norm_num) ((div_lt_iff₀ sd).mpr (by simpa using contra)))
    have rpos : 0 < r := lt_of_le_of_lt (le_max_left _ _) lo
    have large : b < r * Real.sqrt d :=
      (div_lt_iff₀ sd).mp (lt_of_le_of_lt (le_max_right _ _) lo)
    let y : Configuration n d := fun j _ => if j = i then 1 else 0
    have hy : y ∈ unitCube n d := by
      intro j k
      by_cases h : j = i <;> simp [y,h]
    obtain ⟨t,ht,near⟩ := visits y hy ((1-r)/2) (by linarith)
    apply large.not_ge
    apply hb
    refine ⟨t,ht,?_⟩
    intro j hj
    apply Real.le_sqrt_of_sq_le
    calc
      (r * Real.sqrt d)^2 = ∑ _k : Fin d, r^2 := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]; simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        have a := (abs_lt.mp (near i k)).1
        have b' := (abs_lt.mp (near j k)).2
        simp only [y,if_pos rfl,if_neg hj,sub_zero] at a b'
        have bound : r ≤ position x v t i k - position x v t j k := by linarith
        exact pow_le_pow_left₀ rpos.le bound 2

private lemma cluster {n d : ℕ} (hd : 0 < d) {x v : Configuration n d}
    (visits : VisitsEveryConfiguration x v) :
    IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
      FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0 := by
  constructor
  · rintro u ⟨_,s,_,hs,_,rfl⟩
    exact pow_nonneg hs _
  · intro b hb
    by_contra! pos
    let s := min 1 (b/2)
    have hs : 0 < s := lt_min (by norm_num) (by linarith)
    have h1 : s ≤ 1 := min_le_left _ _
    have small : s < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have zeroConfig : (fun _ _ => 0) ∈ unitCube n d := by intro i k; simp
    obtain ⟨t,ht,near⟩ := visits _ zeroConfig s hs
    have fits : FitsInSubcube (position x v t) s := by
      refine ⟨fun _ => 0, fun k => ⟨le_rfl,by simpa using h1,fun i => ⟨(stays _).1,?_⟩⟩⟩
      simpa using ((abs_lt.mp (near i k)).2.le)
    have hpow : s^d ≤ s := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le h1)
    exact small.not_ge (le_trans (hb ⟨t,s,ht,hs.le,fits,rfl⟩) hpow)

private lemma doubleAngle (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (h : a^2 ≤ s) :
    Real.cos (2 * Real.arccos (a / Real.sqrt s)) = 2 * a^2 / s - 1 := by
  have hroot := Real.sqrt_pos.mpr hs
  have hsmall := Real.le_sqrt_of_sq_le h
  rw [Real.cos_two_mul,Real.cos_arccos (by have := div_nonneg ha hroot.le; linarith)
    ((div_le_one hroot).mpr hsmall),div_pow,Real.sq_sqrt hs.le]
  ring

private def doubleCos (i j : Fin 2) : ℚ :=
  if i = 0 then (if j = 0 then -3/5 else 3/5)
  else (if j = 0 then -35/37 else 35/37)

private lemma angleValue (i j : Fin 2) :
    Real.cos (2 * axisAngle exampleVelocity i j) = doubleCos i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axisAngle,exampleVelocity,separation,Fin.sum_univ_two,doubleCos] <;>
    try rw [← one_div (Real.sqrt _)]
  all_goals rw [doubleAngle _ _ (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

private lemma exampleAngles : MeetsSpeedAndAngleConditions exampleVelocity := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    all_goals norm_num [exampleVelocity,separation,Fin.sum_univ_two] at h
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    have eq := congrArg (fun t : ℝ => Real.cos (2*t)) h
    change Real.cos (2 * axisAngle exampleVelocity i j) =
      Real.cos (2 * axisAngle exampleVelocity k l) at eq
    rw [angleValue,angleValue] at eq
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | rfl | norm_num [doubleCos] at eq
  · intro i j
    by_contra hn
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hn
    have ht := (div_eq_iff Real.pi_ne_zero).mp hq
    have h := niven (θ := 2 * axisAngle exampleVelocity i j)
      ⟨2*q,by push_cast; rw [ht]; ring⟩ ⟨doubleCos i j,angleValue i j⟩
    rw [angleValue] at h
    fin_cases i <;> fin_cases j <;> norm_num [doubleCos] at h

-- Unfolding the walls reduces this equivalence to density of a linear torus flow.
def H1 : Prop := ∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
    (VisitsEveryConfiguration x v ↔ NoIntegerRelation v)

-- The uniform two-particle separation bound under the weaker angle hypotheses.
def H2 : Prop := ∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
    MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
      2 / 3 ≤ separation (position x v t 0) (position x v t 1)

def H3 : Prop :=
    (∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
      CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
      separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) < 2/3 + ε}) ∧
    0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧
      ∀ t : ℝ, 0 ≤ t → ¬ FitsInSubcube (position x exampleVelocity t) (1/20)}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_177018.main := by
  intro orbit pair exampleCase
  exact ⟨orbit,fun n d hn hd x v hx hv =>
    ⟨lonely hn hd ((orbit n d x v hx).2 hv),cluster hd ((orbit n d x v hx).2 hv)⟩,
    pair,exampleAngles,exampleCase⟩

end OMA.R_mo_177018_R1
