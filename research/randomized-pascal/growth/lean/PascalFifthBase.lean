import Mathlib

/-! Shared definitions and lemmas for MathOverflow 479618.
The row model follows the Open Math Agents formal statement credited to @tox5tox5.
The finite-coin and padded-row proofs come from the project's reduction for this problem.
The rank decomposition and expectation lemmas are reused from the earlier growth certificate. -/

namespace OMA.S_mo_479618

open MeasureTheory ProbabilityTheory Filter

/-- The rule for an interior entry below `a` and `b`: heads gives `a + b`, tails `|a - b|`. -/
def combine (heads : Bool) (a b : ℕ) : ℕ := if heads then a + b else Nat.dist a b

/-- Row `n` of the triangle built with the coin outcomes `c`. -/
def row (c : ℕ × ℕ → Bool) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => List.ofFn fun j : Fin (n + 2) =>
      if (j : ℕ) = 0 ∨ (j : ℕ) = n + 1 then 1
      else combine (c (n + 1, j)) ((row c n).getD ((j : ℕ) - 1) 0) ((row c n).getD j 0)

/-- The arithmetic mean of all numbers in the first `N` rows (rows `0, …, N - 1`). -/
noncomputable def mean (c : ℕ × ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, ((row c n).sum : ℝ)) / ((N : ℝ) * (N + 1) / 2)

end OMA.S_mo_479618


namespace OMA.R_mo_479618_R1

open OMA.S_mo_479618 MeasureTheory ProbabilityTheory Filter

theorem row_agrees {a b : ℕ × ℕ → Bool} {n : ℕ}
    (h : ∀ i j, i ≤ n → 0 < j → j < i → a (i,j) = b (i,j)) : row a n = row b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr := ih (fun i j hi hj hk => h i j (by omega) hj hk)
    simp only [row,hr]
    congr 1
    funext j
    split
    · rfl
    · rw [h _ _ (by omega) (by omega) (by omega)]

theorem finite_coin_formula {Ω J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : J → Ω → Bool) (hm : ∀ j, Measurable (C j)) (hi : iIndepFun C μ)
    (h : ∀ j, μ {ω | C j ω = true} = ENNReal.ofReal p)
    (f : (J → Bool) → ℝ) :
    (∫ ω, f (fun j => C j ω) ∂μ) =
      ∑ e : J → Bool, (∏ j, if e j then p else 1-p) * f e := by
  classical
  let ν := fun j => Measure.map (C j) μ
  have prob (j) (b : Bool) : ((ν j) {b}).toReal = if b then p else 1-p := by
    rw [Measure.map_apply (hm _) (measurableSet_singleton _)]
    cases b with
    | true => exact (congrArg ENNReal.toReal (h j)).trans (ENNReal.toReal_ofReal hp)
    | false =>
      have hs : C j ⁻¹' {false} = {ω | C j ω = true}ᶜ := by ext x; cases h' : C j x <;> simp [h']
      have hme : MeasurableSet {ω | C j ω = true} := hm j (measurableSet_singleton true)
      rw [hs,measure_compl hme (measure_ne_top _ _),measure_univ,h]
      rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hp') ENNReal.one_ne_top]
      simp [hp]
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)).mp hi
  rw [← integral_map (measurable_pi_lambda _ hm).aemeasurable
    (show AEStronglyMeasurable f (μ.map (fun ω j => C j ω)) from (show Measurable f from Measurable.of_discrete).aestronglyMeasurable),
    he,integral_fintype .of_finite]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  exact congrArg (· * f e) (Finset.prod_congr rfl (fun j _ => prob j (e j)))

theorem row_length (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).length = n+1 := by
  cases n <;> simp [row]

theorem left_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD 0 0 = 1 := by
  cases n <;> simp [row,List.getD_eq_getElem?_getD,List.getElem?_ofFn]

theorem right_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
    simp only [row,List.getElem_ofFn,or_true,ite_true]

theorem combine_left (h : Bool) (x : ℕ) : combine h 0 x = x := by
  cases h <;> simp [combine,Nat.dist]
theorem combine_right (h : Bool) (x : ℕ) : combine h x 0 = x := by
  cases h <;> simp [combine,Nat.dist]

theorem past_future_nonneg {Ω J K : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (C : J ⊕ K → Ω → Bool) (hm : ∀ j, Measurable (C j))
    (hi : iIndepFun C μ) (h : ∀ j, μ {ω | C j ω = true} = ENNReal.ofReal p)
    (f : (J → Bool) → (K → Bool) → ℝ)
    (hf : ∀ past, 0 ≤ ∑ next : K → Bool, (∏ k, if next k then p else 1-p) * f past next) :
    0 ≤ ∫ ω, f (fun j => C (.inl j) ω) (fun k => C (.inr k) ω) ∂μ := by
  classical
  rw [finite_coin_formula μ p hp hp' C hm hi h
    (fun e => f (fun j => e (.inl j)) (fun k => e (.inr k)))]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro past _
  simp only [Fintype.prod_sum_type,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,mul_assoc]
  change 0 ≤ ∑ y : K → Bool, (∏ j, if past j then p else 1-p) * ((∏ k, if y k then p else 1-p) * f past y)
  rw [← Finset.mul_sum]
  exact mul_nonneg (Finset.prod_nonneg (fun j _ => by split <;> linarith)) (hf past)

theorem sum_three (f : (Fin 3 → Bool) → ℝ) :
    ∑ e, f e = f ![false,false,false]+f ![false,false,true]+f ![false,true,false]+
      f ![false,true,true]+f ![true,false,false]+f ![true,false,true]+f ![true,true,false]+
      f ![true,true,true] := by
  classical
  rw [show (Finset.univ : Finset (Fin 3 → Bool)) = {![false,false,false],![false,false,true],
    ![false,true,false],![false,true,true],![true,false,false],![true,false,true],
    ![true,true,false],![true,true,true]} by decide]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  ring

theorem padded_rows :
    ∃ entry : (ℕ × ℕ → Bool) → ℕ → ℤ → ℕ,
      (∀ c n j, entry c n j = if 0 ≤ j then (row c n).getD j.toNat 0 else 0) ∧
      (∀ c n j, entry c (n+1) j = combine (c (n+1,j.natAbs)) (entry c n (j-1)) (entry c n j)) ∧
      (∀ c (n k N : ℕ), k+n < N → ∑ j ∈ Finset.range N, entry c n ((j:ℤ)-k) = (row c n).sum) := by
  let entry (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℕ :=
    if 0 ≤ j then (row c n).getD j.toNat 0 else 0
  have entry_nat (c : ℕ × ℕ → Bool) (n j : ℕ) :
      entry c n (j : ℤ) = (row c n).getD j 0 := by simp [entry]

  have entry_above (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) (hj : (n : ℤ) < j) :
      entry c n j = 0 := by
    simp [entry,show 0 ≤ j by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (show (row c n).length ≤ j.toNat by rw [row_length]; omega)]
  have entry_succ (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) :
      entry c (n+1) j = combine (c (n+1,j.natAbs)) (entry c n (j-1)) (entry c n j) := by
    by_cases hj : j < 0
    · simp only [entry,if_neg (show ¬ 0 ≤ j by omega),if_neg (show ¬ 0 ≤ j-1 by omega),combine_left]
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    cases k with
    | zero =>
      rw [entry_nat,entry_nat,left_edge,left_edge]
      simp [entry,combine_left]
    | succ k =>
      rw [show (↑(k+1) : ℤ)-1 = (k : ℤ) by omega,entry_nat,entry_nat,entry_nat]
      by_cases hk : k < n
      · rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
        simp only [row,List.getElem_ofFn,show ¬ (k+1=0 ∨ k+1=n+1) by omega,if_false,
          Nat.add_one_sub_one,Int.natAbs_natCast]
      · by_cases he : k = n
        · subst k
          rw [right_edge,right_edge,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [row_length])]
          simp [combine_right]
        · have he₁ : (row c (n+1)).length ≤ k+1 := by rw [row_length]; omega
          have he₂ : (row c n).length ≤ k := by rw [row_length]; omega
          simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none he₁,List.getElem?_eq_none he₂,
            List.getElem?_eq_none (Nat.le_succ_of_le he₂),combine_left]
  have entry_sum (c : ℕ × ℕ → Bool) (n k N : ℕ) (hs : k+n < N) :
      ∑ j ∈ Finset.range N, entry c n ((j:ℤ)-k) = (row c n).sum := by
    let l := row c n
    have hl : l.length = n+1 := row_length _ _
    have hN : N = k+(n+1)+(N-(k+(n+1))) := by omega
    rw [hN,Finset.sum_range_add,Finset.sum_range_add]
    have hpre : ∑ j ∈ Finset.range k, entry c n ((j:ℤ)-k) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have := Finset.mem_range.mp hj
      simp only [entry,if_neg (show ¬ 0 ≤ (j:ℤ)-k by omega)]
    have hpost : ∑ j ∈ Finset.range (N-(k+(n+1))),
        entry c n ((↑(k+(n+1)+j):ℤ)-k) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply entry_above
      omega
    rw [hpre,hpost,zero_add,add_zero]
    simp only [Nat.cast_add,add_sub_cancel_left,entry_nat]
    change ∑ j ∈ Finset.range (n+1), l.getD j 0 = l.sum
    rw [← hl,← Fin.sum_univ_eq_sum_range,← Fin.sum_ofFn]
    have he : List.ofFn (fun j : Fin l.length => l.getD j 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [List.getD_eq_getElem _ _ hj]
    rw [he]
  exact ⟨entry,fun _ _ _ => rfl,entry_succ,entry_sum⟩

end OMA.R_mo_479618_R1


namespace PascalSupport

abbrev Four := Fin 4 → ℤ

def dot (t A : Four) : ℤ := ∑ j, t j*A j

theorem dot_le {a b t : Four} (ht : ∀ j, 0 ≤ t j) (h : ∀ j, a j ≤ b j) : dot t a ≤ dot t b :=
  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (ht j))

end PascalSupport


namespace PascalMasks

open PascalSupport

def level (k : ℕ) : Four := fun j => if j.val ≤ k then 1 else 0

def gap (a b : ℕ) : Four :=
  if b ≤ a then level a-level b else level b-level a

def headBit (mask j : ℕ) : Bool := (mask / (2^(2-j))) % 2 = 1

def gate (h : Bool) (a b : ℤ) := if h then a+b else |a-b|

def gateVec (h : Bool) (a b : ℕ) : Four := if h then level a+level b else gap a b

theorem dot_add (a b t : Four) : dot t (a+b) = dot t a + dot t b := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem dot_sub (a b t : Four) : dot t (a-b) = dot t a - dot t b := by
  simp [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem dot_level_mono (t : Four) (ht : ∀ j, 0 ≤ t j) {a b : ℕ} (h : a ≤ b) :
    dot t (level a) ≤ dot t (level b) := by
  apply dot_le ht
  intro j
  simp only [level]
  split <;> split <;> omega

theorem dot_gap (a b : ℕ) (t : Four) (ht : ∀ j, 0 ≤ t j) :
    dot t (gap a b) = abs (dot t (level a)-dot t (level b)) := by
  unfold gap
  split
  · rename_i h
    rw [dot_sub,abs_of_nonneg (sub_nonneg.mpr (dot_level_mono t ht h))]
  · rename_i h
    rw [dot_sub,abs_of_nonpos (sub_nonpos.mpr (dot_level_mono t ht (le_of_not_ge h)))]
    ring

theorem dot_gate (h : Bool) (a b : ℕ) (t : Four) (ht : ∀ j, 0 ≤ t j) :
    dot t (gateVec h a b) = gate h (dot t (level a)) (dot t (level b)) := by
  cases h <;> simp [gateVec,gate,dot_add,dot_gap,ht]

end PascalMasks


namespace PascalData

def ranks : ℕ → Fin 4 → ℕ
  | 0 => ![0,1,2,3]
  | 1 => ![0,1,3,2]
  | 2 => ![0,2,1,3]
  | 3 => ![0,2,3,1]
  | 4 => ![0,3,1,2]
  | 5 => ![0,3,2,1]
  | 6 => ![1,0,2,3]
  | 7 => ![1,0,3,2]
  | 8 => ![1,2,0,3]
  | 9 => ![1,2,3,0]
  | 10 => ![1,3,0,2]
  | 11 => ![1,3,2,0]
  | 12 => ![2,0,1,3]
  | 13 => ![2,0,3,1]
  | 14 => ![2,1,0,3]
  | 15 => ![2,1,3,0]
  | 16 => ![2,3,0,1]
  | 17 => ![2,3,1,0]
  | 18 => ![3,0,1,2]
  | 19 => ![3,0,2,1]
  | 20 => ![3,1,0,2]
  | 21 => ![3,1,2,0]
  | 22 => ![3,2,0,1]
  | 23 => ![3,2,1,0]
  | _ => ![0,1,2,3]

end PascalData


namespace PascalOrder

open PascalSupport PascalMasks PascalData

set_option maxHeartbeats 3000000 in
theorem ordered (x : Fin 4 → ℤ) (hx : ∀ j, 0 ≤ x j) :
    ∃ (idx : Fin 24) (T : Four), (∀ j, 0 ≤ T j) ∧ ∀ j, dot T (level (ranks idx j)) = x j := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 2) (x 3) with h23 | h32
    · rcases le_total (x 0) (x 2) with h02 | h20
      · rcases le_total (x 1) (x 2) with h12 | h21
        · refine ⟨0, ![x 0,x 1-x 0,x 2-x 1,x 3-x 2], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 0)*1+(x 1-x 0)*0+(x 2-x 1)*0+(x 3-x 2)*0 = x 0; ring
            · change (x 0)*1+(x 1-x 0)*1+(x 2-x 1)*0+(x 3-x 2)*0 = x 1; ring
            · change (x 0)*1+(x 1-x 0)*1+(x 2-x 1)*1+(x 3-x 2)*0 = x 2; ring
            · change (x 0)*1+(x 1-x 0)*1+(x 2-x 1)*1+(x 3-x 2)*1 = x 3; ring
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨2, ![x 0,x 2-x 0,x 1-x 2,x 3-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 2-x 0)*0+(x 1-x 2)*0+(x 3-x 1)*0 = x 0; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 1-x 2)*1+(x 3-x 1)*0 = x 1; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 1-x 2)*0+(x 3-x 1)*0 = x 2; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 1-x 2)*1+(x 3-x 1)*1 = x 3; ring
          · refine ⟨4, ![x 0,x 2-x 0,x 3-x 2,x 1-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 2-x 0)*0+(x 3-x 2)*0+(x 1-x 3)*0 = x 0; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 3-x 2)*1+(x 1-x 3)*1 = x 1; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 3-x 2)*0+(x 1-x 3)*0 = x 2; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 3-x 2)*1+(x 1-x 3)*0 = x 3; ring
      · rcases le_total (x 0) (x 3) with h03 | h30
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨8, ![x 2,x 0-x 2,x 1-x 0,x 3-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 0-x 2)*1+(x 1-x 0)*0+(x 3-x 1)*0 = x 0; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 1-x 0)*1+(x 3-x 1)*0 = x 1; ring
              · change (x 2)*1+(x 0-x 2)*0+(x 1-x 0)*0+(x 3-x 1)*0 = x 2; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 1-x 0)*1+(x 3-x 1)*1 = x 3; ring
          · refine ⟨10, ![x 2,x 0-x 2,x 3-x 0,x 1-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 0-x 2)*1+(x 3-x 0)*0+(x 1-x 3)*0 = x 0; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 3-x 0)*1+(x 1-x 3)*1 = x 1; ring
              · change (x 2)*1+(x 0-x 2)*0+(x 3-x 0)*0+(x 1-x 3)*0 = x 2; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 3-x 0)*1+(x 1-x 3)*0 = x 3; ring
        · refine ⟨16, ![x 2,x 3-x 2,x 0-x 3,x 1-x 0], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 2)*1+(x 3-x 2)*1+(x 0-x 3)*1+(x 1-x 0)*0 = x 0; ring
            · change (x 2)*1+(x 3-x 2)*1+(x 0-x 3)*1+(x 1-x 0)*1 = x 1; ring
            · change (x 2)*1+(x 3-x 2)*0+(x 0-x 3)*0+(x 1-x 0)*0 = x 2; ring
            · change (x 2)*1+(x 3-x 2)*1+(x 0-x 3)*0+(x 1-x 0)*0 = x 3; ring
    · rcases le_total (x 0) (x 3) with h03 | h30
      · rcases le_total (x 1) (x 2) with h12 | h21
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨1, ![x 0,x 1-x 0,x 3-x 1,x 2-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 1-x 0)*0+(x 3-x 1)*0+(x 2-x 3)*0 = x 0; ring
              · change (x 0)*1+(x 1-x 0)*1+(x 3-x 1)*0+(x 2-x 3)*0 = x 1; ring
              · change (x 0)*1+(x 1-x 0)*1+(x 3-x 1)*1+(x 2-x 3)*1 = x 2; ring
              · change (x 0)*1+(x 1-x 0)*1+(x 3-x 1)*1+(x 2-x 3)*0 = x 3; ring
          · refine ⟨3, ![x 0,x 3-x 0,x 1-x 3,x 2-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 3-x 0)*0+(x 1-x 3)*0+(x 2-x 1)*0 = x 0; ring
              · change (x 0)*1+(x 3-x 0)*1+(x 1-x 3)*1+(x 2-x 1)*0 = x 1; ring
              · change (x 0)*1+(x 3-x 0)*1+(x 1-x 3)*1+(x 2-x 1)*1 = x 2; ring
              · change (x 0)*1+(x 3-x 0)*1+(x 1-x 3)*0+(x 2-x 1)*0 = x 3; ring
        · refine ⟨5, ![x 0,x 3-x 0,x 2-x 3,x 1-x 2], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 0)*1+(x 3-x 0)*0+(x 2-x 3)*0+(x 1-x 2)*0 = x 0; ring
            · change (x 0)*1+(x 3-x 0)*1+(x 2-x 3)*1+(x 1-x 2)*1 = x 1; ring
            · change (x 0)*1+(x 3-x 0)*1+(x 2-x 3)*1+(x 1-x 2)*0 = x 2; ring
            · change (x 0)*1+(x 3-x 0)*1+(x 2-x 3)*0+(x 1-x 2)*0 = x 3; ring
      · rcases le_total (x 0) (x 2) with h02 | h20
        · rcases le_total (x 1) (x 2) with h12 | h21
          · refine ⟨9, ![x 3,x 0-x 3,x 1-x 0,x 2-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 0-x 3)*1+(x 1-x 0)*0+(x 2-x 1)*0 = x 0; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 1-x 0)*1+(x 2-x 1)*0 = x 1; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 1-x 0)*1+(x 2-x 1)*1 = x 2; ring
              · change (x 3)*1+(x 0-x 3)*0+(x 1-x 0)*0+(x 2-x 1)*0 = x 3; ring
          · refine ⟨11, ![x 3,x 0-x 3,x 2-x 0,x 1-x 2], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 0-x 3)*1+(x 2-x 0)*0+(x 1-x 2)*0 = x 0; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 2-x 0)*1+(x 1-x 2)*1 = x 1; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 2-x 0)*1+(x 1-x 2)*0 = x 2; ring
              · change (x 3)*1+(x 0-x 3)*0+(x 2-x 0)*0+(x 1-x 2)*0 = x 3; ring
        · refine ⟨17, ![x 3,x 2-x 3,x 0-x 2,x 1-x 0], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 3)*1+(x 2-x 3)*1+(x 0-x 2)*1+(x 1-x 0)*0 = x 0; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 0-x 2)*1+(x 1-x 0)*1 = x 1; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 0-x 2)*0+(x 1-x 0)*0 = x 2; ring
            · change (x 3)*1+(x 2-x 3)*0+(x 0-x 2)*0+(x 1-x 0)*0 = x 3; ring
  · rcases le_total (x 2) (x 3) with h23 | h32
    · rcases le_total (x 0) (x 3) with h03 | h30
      · rcases le_total (x 0) (x 2) with h02 | h20
        · refine ⟨6, ![x 1,x 0-x 1,x 2-x 0,x 3-x 2], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 1)*1+(x 0-x 1)*1+(x 2-x 0)*0+(x 3-x 2)*0 = x 0; ring
            · change (x 1)*1+(x 0-x 1)*0+(x 2-x 0)*0+(x 3-x 2)*0 = x 1; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 2-x 0)*1+(x 3-x 2)*0 = x 2; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 2-x 0)*1+(x 3-x 2)*1 = x 3; ring
        · rcases le_total (x 1) (x 2) with h12 | h21
          · refine ⟨12, ![x 1,x 2-x 1,x 0-x 2,x 3-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 1)*1+(x 2-x 1)*1+(x 0-x 2)*1+(x 3-x 0)*0 = x 0; ring
              · change (x 1)*1+(x 2-x 1)*0+(x 0-x 2)*0+(x 3-x 0)*0 = x 1; ring
              · change (x 1)*1+(x 2-x 1)*1+(x 0-x 2)*0+(x 3-x 0)*0 = x 2; ring
              · change (x 1)*1+(x 2-x 1)*1+(x 0-x 2)*1+(x 3-x 0)*1 = x 3; ring
          · refine ⟨14, ![x 2,x 1-x 2,x 0-x 1,x 3-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 1-x 2)*1+(x 0-x 1)*1+(x 3-x 0)*0 = x 0; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 0-x 1)*0+(x 3-x 0)*0 = x 1; ring
              · change (x 2)*1+(x 1-x 2)*0+(x 0-x 1)*0+(x 3-x 0)*0 = x 2; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 0-x 1)*1+(x 3-x 0)*1 = x 3; ring
      · rcases le_total (x 1) (x 2) with h12 | h21
        · refine ⟨18, ![x 1,x 2-x 1,x 3-x 2,x 0-x 3], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 1)*1+(x 2-x 1)*1+(x 3-x 2)*1+(x 0-x 3)*1 = x 0; ring
            · change (x 1)*1+(x 2-x 1)*0+(x 3-x 2)*0+(x 0-x 3)*0 = x 1; ring
            · change (x 1)*1+(x 2-x 1)*1+(x 3-x 2)*0+(x 0-x 3)*0 = x 2; ring
            · change (x 1)*1+(x 2-x 1)*1+(x 3-x 2)*1+(x 0-x 3)*0 = x 3; ring
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨20, ![x 2,x 1-x 2,x 3-x 1,x 0-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 1-x 2)*1+(x 3-x 1)*1+(x 0-x 3)*1 = x 0; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 3-x 1)*0+(x 0-x 3)*0 = x 1; ring
              · change (x 2)*1+(x 1-x 2)*0+(x 3-x 1)*0+(x 0-x 3)*0 = x 2; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 3-x 1)*1+(x 0-x 3)*0 = x 3; ring
          · refine ⟨22, ![x 2,x 3-x 2,x 1-x 3,x 0-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 3-x 2)*1+(x 1-x 3)*1+(x 0-x 1)*1 = x 0; ring
              · change (x 2)*1+(x 3-x 2)*1+(x 1-x 3)*1+(x 0-x 1)*0 = x 1; ring
              · change (x 2)*1+(x 3-x 2)*0+(x 1-x 3)*0+(x 0-x 1)*0 = x 2; ring
              · change (x 2)*1+(x 3-x 2)*1+(x 1-x 3)*0+(x 0-x 1)*0 = x 3; ring
    · rcases le_total (x 0) (x 2) with h02 | h20
      · rcases le_total (x 0) (x 3) with h03 | h30
        · refine ⟨7, ![x 1,x 0-x 1,x 3-x 0,x 2-x 3], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 1)*1+(x 0-x 1)*1+(x 3-x 0)*0+(x 2-x 3)*0 = x 0; ring
            · change (x 1)*1+(x 0-x 1)*0+(x 3-x 0)*0+(x 2-x 3)*0 = x 1; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 3-x 0)*1+(x 2-x 3)*1 = x 2; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 3-x 0)*1+(x 2-x 3)*0 = x 3; ring
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨13, ![x 1,x 3-x 1,x 0-x 3,x 2-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 1)*1+(x 3-x 1)*1+(x 0-x 3)*1+(x 2-x 0)*0 = x 0; ring
              · change (x 1)*1+(x 3-x 1)*0+(x 0-x 3)*0+(x 2-x 0)*0 = x 1; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 0-x 3)*1+(x 2-x 0)*1 = x 2; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 0-x 3)*0+(x 2-x 0)*0 = x 3; ring
          · refine ⟨15, ![x 3,x 1-x 3,x 0-x 1,x 2-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 1-x 3)*1+(x 0-x 1)*1+(x 2-x 0)*0 = x 0; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 0-x 1)*0+(x 2-x 0)*0 = x 1; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 0-x 1)*1+(x 2-x 0)*1 = x 2; ring
              · change (x 3)*1+(x 1-x 3)*0+(x 0-x 1)*0+(x 2-x 0)*0 = x 3; ring
      · rcases le_total (x 1) (x 2) with h12 | h21
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨19, ![x 1,x 3-x 1,x 2-x 3,x 0-x 2], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 1)*1+(x 3-x 1)*1+(x 2-x 3)*1+(x 0-x 2)*1 = x 0; ring
              · change (x 1)*1+(x 3-x 1)*0+(x 2-x 3)*0+(x 0-x 2)*0 = x 1; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 2-x 3)*1+(x 0-x 2)*0 = x 2; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 2-x 3)*0+(x 0-x 2)*0 = x 3; ring
          · refine ⟨21, ![x 3,x 1-x 3,x 2-x 1,x 0-x 2], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 1-x 3)*1+(x 2-x 1)*1+(x 0-x 2)*1 = x 0; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 2-x 1)*0+(x 0-x 2)*0 = x 1; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 2-x 1)*1+(x 0-x 2)*0 = x 2; ring
              · change (x 3)*1+(x 1-x 3)*0+(x 2-x 1)*0+(x 0-x 2)*0 = x 3; ring
        · refine ⟨23, ![x 3,x 2-x 3,x 1-x 2,x 0-x 1], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 3)*1+(x 2-x 3)*1+(x 1-x 2)*1+(x 0-x 1)*1 = x 0; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 1-x 2)*1+(x 0-x 1)*0 = x 1; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 1-x 2)*0+(x 0-x 1)*0 = x 2; ring
            · change (x 3)*1+(x 2-x 3)*0+(x 1-x 2)*0+(x 0-x 1)*0 = x 3; ring

end PascalOrder


namespace PascalBias

open PascalSupport PascalMasks OMA.S_mo_479618

def mix (t : ℝ) (i : Fin 4) : ℝ :=
  (Nat.choose 3 i : ℝ)*t^i.val*(1-t)^(3-i.val)

def outcome (p : ℝ) (mask : ℕ) : ℝ :=
  (if headBit mask 0 then p else 1-p)*(if headBit mask 1 then p else 1-p)*
    (if headBit mask 2 then p else 1-p)

theorem mix_total (t : ℝ) : ∑ i : Fin 4, mix t i = 1 := by
  norm_num [mix,Fin.sum_univ_four,Nat.choose] <;> ring

theorem gate_nat (b : Bool) (x y : ℕ) : gate b x y = (combine b x y : ℤ) := by
  cases b
  · simp only [gate,combine,Bool.false_eq_true,↓reduceIte,Nat.dist]
    by_cases h : x ≤ y
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by omega)]
      ring
    · have h' := le_of_not_ge h
      rw [Nat.sub_eq_zero_of_le h',add_zero,Nat.cast_sub h',abs_of_nonneg (by omega)]
  · simp [gate,combine]

theorem cube_eq (p : ℝ) (f : Bool → Bool → Bool → ℝ) :
    (∑ m : Fin 8, outcome p m * f (headBit m 0) (headBit m 1) (headBit m 2)) =
    ∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p)*f (v 0) (v 1) (v 2) := by
  rw [OMA.R_mo_479618_R1.sum_three]
  have hh (x y : Bool) : Matrix.vecHead (Matrix.vecTail ![x,y]) = y := rfl
  have last (a b c : Bool) : ![a,b,c] (2:Fin 3) = c := rfl
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_three,headBit,outcome,last,hh]
  <;> ring

end PascalBias


namespace PascalFlux

open OMA.S_mo_479618

def cell (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j then (row c n).getD j.toNat 0 else 0

theorem padded : (∀ c n j, cell c (n+1) j =
    combine (c (n+1,j.natAbs)) (cell c n (j-1)) (cell c n j)) ∧
    (∀ c (n k N : ℕ), k+n < N →
      ∑ j ∈ Finset.range N, cell c n ((j:ℤ)-k) = (row c n).sum) := by
  obtain ⟨e,he,hr,hs⟩ := OMA.R_mo_479618_R1.padded_rows
  have hid : e = cell := funext₂ (fun c n => funext (he c n))
  subst e
  exact ⟨hr,hs⟩

theorem cell_neg (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) (h : j < 0) : cell c n j = 0 := by
  simp only [cell,if_neg (not_le.mpr h)]

theorem cell_above (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) (hj : (n:ℤ) < j) : cell c n j = 0 := by
  simp [cell,show 0 ≤ j by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_none
    (show (row c n).length ≤ j.toNat by rw [OMA.R_mo_479618_R1.row_length]; omega)]

def ticket (n : ℕ) (j : ℤ) : ℕ := if j < 0 then n+6+j.natAbs else j.toNat

theorem ticket_succ (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) :
    cell c (n+1) j = combine (c (n+1,ticket n j)) (cell c n (j-1)) (cell c n j) := by
  rw [padded.1]
  by_cases h : j<0
  · rw [cell_neg _ _ _ h,cell_neg _ _ _ (by omega),OMA.R_mo_479618_R1.combine_left,
      OMA.R_mo_479618_R1.combine_left]
  · have he : j.natAbs = j.toNat := by omega
    simp [ticket,h,he]

end PascalFlux


namespace PascalExpectation

open OMA.S_mo_479618 OMA.R_mo_479618_R1 PascalFlux MeasureTheory ProbabilityTheory

abbrev Hist (n : ℕ) := Fin (n+1) × Fin (n+1)
def loc {n : ℕ} (j : Hist n) : ℕ × ℕ := (j.1.val,j.2.val)
def extend {n : ℕ} (e : Hist n → Bool) (i : ℕ × ℕ) : Bool :=
  if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false

theorem hist_id (c : ℕ × ℕ → Bool) (n : ℕ) :
    row (extend (n:=n) (fun i => c (loc i))) n = row c n := by
  apply row_agrees
  intro i j hi _ hj
  simp [extend,loc,hi,show j ≤ n by omega]

theorem cell_id (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) :
    cell (extend (n:=n) (fun i => c (loc i))) n j = cell c n j := by
  simp only [cell,hist_id]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

theorem row_test (hm : ∀ i, Measurable (C i)) (n : ℕ) (f : (ℤ → ℕ) → ℝ) :
    Integrable (fun ω => f (cell (fun i => C i ω) n)) μ := by
  let H (ω : Ω) (j : Hist n) := C (loc j) ω
  let F (e : Hist n → Bool) := f (cell (extend e) n)
  have hH : Measurable H := measurable_pi_lambda _ (fun j => hm _)
  have hF : Integrable F (μ.map H) := .of_finite
  apply (hF.comp_aemeasurable hH.aemeasurable).congr
  exact .of_forall (fun ω => congrArg f (funext (cell_id (fun i => C i ω) n)))

end PascalExpectation


namespace PascalFinish

open OMA.S_mo_479618 OMA.R_mo_479618_R1 PascalFlux PascalExpectation MeasureTheory ProbabilityTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

theorem mass_test (hm : ∀ i, Measurable (C i)) (n : ℕ) :
    Integrable (fun ω => ((row (fun i => C i ω) n).sum : ℝ)) μ := by
  apply (row_test μ C hm n (fun x => (∑ j ∈ Finset.range (n+1), (x j : ℝ)))).congr
  refine .of_forall fun ω => ?_
  have h := padded.2 (fun i => C i ω) n 0 (n+1) (by omega)
  simpa using congrArg ((↑) : ℕ → ℝ) h

end PascalFinish
