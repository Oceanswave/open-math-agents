import OMAStatements.S_mo_479618
import Mathlib.Data.Nat.Choose.Lucas

/-! Finite probability estimates, residue equidistribution, and a lower bound
for the expected mean in the randomized Pascal triangle. -/

namespace PascalFiniteLaw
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

end PascalFiniteLaw

section
open OMA.S_mo_479618 Finset
namespace PascalParityWindow

def entry (c : ℕ × ℕ → Bool) (n j : ℕ) := (row c n).getD j 0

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

theorem entry_inner (c : ℕ × ℕ → Bool) {n j : ℕ} (hj : j<n) :
    entry c (n+1) (j+1) = combine (c (n+1,j+1)) (entry c n j) (entry c n (j+1)) := by
  unfold entry
  rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
  simp only [row,List.getElem_ofFn,show ¬(j+1=0 ∨ j+1=n+1) by omega,if_false,Nat.add_one_sub_one]

theorem combine_mod (h : Bool) (a b : ℕ) : combine h a b % 2 = (a+b)%2 := by
  cases h <;> simp [combine,Nat.dist] <;> omega

theorem entry_parity (c : ℕ × ℕ → Bool) (n j : ℕ) (hj : j≤n) :
    entry c n j % 2 = n.choose j % 2 := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega,entry,row]
  | succ n ih =>
    cases j with
    | zero => simp only [entry,left_edge,Nat.choose_zero_right]
    | succ j =>
      by_cases eq : j=n
      · subst j
        simp only [entry,right_edge,Nat.choose_self]
      · have lt : j<n := by omega
        rw [entry_inner c lt,combine_mod,Nat.choose_succ_succ']
        have a := ih j lt.le
        have b := ih (j+1) lt
        omega

/-- The sign of the second binary digit. -/
def flag (n : ℕ) : ℝ := if n%4 < 2 then 1 else -1

theorem abs_flag (n : ℕ) : |flag n| = 1 := by unfold flag; split <;> norm_num
theorem flag_sq (n : ℕ) : flag n ^ 2 = 1 := by unfold flag; split <;> norm_num

theorem even_step (h : Bool) {a b : ℕ} (ha : a%2=0) (hb : b%2=0) :
    combine h a b%2=0 ∧ flag (combine h a b)=flag a*flag b := by
  refine ⟨by rw [combine_mod]; omega,?_⟩
  cases h <;> simp only [combine, Bool.false_eq_true,if_false,if_true,Nat.dist,flag]
  all_goals split_ifs <;> first | rfl | (exfalso; omega) | norm_num

theorem odd_seed (h : Bool) {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    combine h a b%2=0 ∧ flag (combine h a b)=flag (Nat.dist a b)*(if h then -1 else 1) := by
  refine ⟨by rw [combine_mod]; omega,?_⟩
  cases h with
  | false => simp [combine]
  | true =>
    simp only [combine,if_true,mul_neg_one]
    unfold flag Nat.dist
    split_ifs <;> first | (exfalso; omega) | norm_num

def window (op : ℕ → ℕ → Bool) (z : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => z j
  | r+1, j => combine (op r j) (window op z r j) (window op z r (j+1))

private theorem convolution (g : ℕ → ℝ) (r j : ℕ) :
    (∏ k ∈ range (r+1), g (j+k) ^ r.choose k) *
    (∏ k ∈ range (r+1), g (j+1+k) ^ r.choose k) =
    ∏ k ∈ range (r+2), g (j+k) ^ (r+1).choose k := by
  conv_lhs => lhs; rw [prod_range_succ']
  conv_rhs => rw [prod_range_succ']
  simp only [Nat.choose_zero_right,pow_one,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,
    Nat.choose_succ_succ',pow_add,prod_mul_distrib]
  rw [prod_range_succ (fun k => g (j+(k+1)) ^ r.choose (k+1)) r]
  simp [Nat.choose_eq_zero_of_lt (by omega : r<r+1)]
  ring

/-- In an even triangle, all future coins disappear from the second binary
digit. The initial signs occur with Pascal multiplicities. -/
theorem window_flag (op : ℕ → ℕ → Bool) (z : ℕ → ℕ) (r j : ℕ)
    (even : ∀ k ≤ r, z (j+k)%2=0) :
    window op z r j%2=0 ∧ flag (window op z r j) =
      ∏ k ∈ range (r+1), flag (z (j+k)) ^ r.choose k := by
  induction r generalizing j with
  | zero => simpa [window] using even 0 le_rfl
  | succ r ih =>
    obtain ⟨e,l⟩ := ih j (fun k hk => even k (by omega))
    obtain ⟨f,h⟩ := ih (j+1) (fun k hk => by
      simpa only [Nat.add_assoc,Nat.add_comm 1] using even (k+1) (by omega))
    obtain ⟨ee,ef⟩ := even_step (op r j) e f
    exact ⟨ee,ef.trans ((congrArg₂ (·*·) l h).trans (convolution (fun i => flag (z i)) r j))⟩

end PascalParityWindow
end

section
open Finset
namespace PascalCoinSpectrum

def law (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def flip (b : Bool) : ℝ := if b then -1 else 1

theorem coin_product {J : Type} [Fintype J] [DecidableEq J] (p : ℝ)
    (offset : J → ℝ) (mult : J → ℕ) :
    (∑ e : J → Bool, (∏ i, law p (e i)) * ∏ i, (offset i * flip (e i))^(mult i)) =
      (∏ i, (offset i)^(mult i)) *
        (1-2*p) ^ ((univ : Finset J).filter (fun i => Odd (mult i))).card := by
  classical
  have one (i : J) : (∑ b : Bool, law p b * (offset i * flip b)^(mult i)) =
      (offset i)^mult i * (if Odd (mult i) then (1-2*p) else 1) := by
    rw [Fintype.sum_bool]
    rcases Nat.even_or_odd (mult i) with h|h
    · have no : ¬ Odd (mult i) := Nat.not_odd_iff_even.mpr h
      have pow : (-1:ℝ)^(mult i) = 1 := h.neg_one_pow
      simp only [law,flip,Bool.false_eq_true,if_false,if_true,mul_pow,one_pow,pow,if_neg no,mul_one]
      ring
    · have pow : (-1:ℝ)^(mult i) = -1 := h.neg_one_pow
      simp only [law,flip,Bool.false_eq_true,if_false,if_true,mul_pow,one_pow,pow,if_pos h,mul_one]
      ring
  calc
    _ = ∑ e : J → Bool, ∏ i, law p (e i)*(offset i*flip (e i))^(mult i) := by
      apply sum_congr rfl; intro e _; exact (prod_mul_distrib).symm
    _ = ∏ i, ∑ b : Bool, law p b * (offset i*flip b)^(mult i) := (Fintype.prod_sum (fun (i : J) (b : Bool) => law p b * (offset i * flip b) ^ mult i)).symm
    _ = _ := by
      simp_rw [one]
      rw [prod_mul_distrib]
      congr 1
      rw [← prod_filter]
      simp

theorem abs_coin_product {J : Type} [Fintype J] [DecidableEq J] (p : ℝ)
    (offset : J → ℝ) (unit : ∀ i, |offset i| = 1) (mult : J → ℕ) :
    |∑ e : J → Bool, (∏ i, law p (e i)) * ∏ i, (offset i * flip (e i))^(mult i)| =
      |1-2*p| ^ ((univ : Finset J).filter (fun i => Odd (mult i))).card := by
  rw [coin_product,abs_mul,Finset.abs_prod,abs_pow]
  simp [abs_pow,unit]

end PascalCoinSpectrum
end

section
open MeasureTheory ProbabilityTheory Finset OMA.S_mo_479618
open PascalFiniteLaw (row_agrees finite_coin_formula)
open PascalParityWindow PascalCoinSpectrum
namespace PascalWindowBias

def count (r : ℕ) : ℕ := (univ.filter (fun i : Fin (r+1) => Odd (r.choose i))).card

private theorem realize (c : ℕ × ℕ → Bool) (m b r j : ℕ) (hw : b+j+r+1 ≤ m) :
    let x (i : ℕ) := entry c m (b+i)
    let z (i : ℕ) := combine (c (m+1,b+i+1)) (x i) (x (i+1))
    let op (u i : ℕ) := c (m+1+u+1,b+i+u+2)
    window op z r j = entry c (m+1+r) (b+j+r+1) := by
  induction r generalizing j with
  | zero =>
    simp only [Nat.add_zero,window]
    rw [entry_inner _ (by omega : b+j < m)]
    simp [Nat.add_assoc]
  | succ r ih =>
    dsimp only [window]
    rw [ih j (by omega),ih (j+1) (by omega)]
    rw [show m+1+(r+1)=m+1+r+1 by omega,show b+j+(r+1)+1=(b+j+r+1)+1 by omega,
      entry_inner _ (by omega : b+j+r+1 < m+1+r)]
    simp only [Nat.add_assoc,Nat.add_comm 1]

private theorem entry_factor (c : ℕ × ℕ → Bool) (m b r : ℕ) (hw : b+r+1 ≤ m)
    (odd : ∀ k  ≤  r+1, m.choose (b+k)%2=1) :
    flag (entry c (m+1+r) (b+r+1)) =
      ∏ i : Fin (r+1), (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
        flip (c (m+1,b+i+1))) ^ (r.choose i) := by
  let x (i : ℕ) := entry c m (b+i)
  let z (i : ℕ) := combine (c (m+1,b+i+1)) (x i) (x (i+1))
  let op (u i : ℕ) := c (m+1+u+1,b+i+u+2)
  have odds (i : ℕ) (hi : i ≤ r+1) : x i % 2 = 1 :=
    (entry_parity c m (b+i) (by omega)).trans (odd i hi)
  have seed (i : ℕ) (hi : i ≤ r) := odd_seed (c (m+1,b+i+1)) (odds i (by omega)) (odds (i+1) (by omega))
  have actual : window op z r 0 = entry c (m+1+r) (b+r+1) := by
    simpa only [Nat.add_zero] using realize c m b r 0 (by omega)
  rw [← actual,(window_flag op z r 0 (by intro k hk;simpa only [Nat.zero_add] using (seed k hk).1)).2]
  rw [Fin.prod_univ_eq_prod_range (fun i => (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
    flip (c (m+1,b+i+1))) ^ (r.choose i))]
  apply prod_congr rfl
  intro i hi
  have h := (seed i (by have := mem_range.mp hi; omega)).2
  simpa only [Nat.zero_add,z,x,PascalCoinSpectrum.flip,Nat.add_assoc] using congrArg (fun v : ℝ => v^(r.choose i)) h

private theorem mixed_sum {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (p : ℝ) (f : (J → Bool) → (K → Bool) → ℝ) :
    (∑ e : (J ⊕ K) → Bool, (∏ i, law p (e i))*f (fun j => e (.inl j)) (fun k => e (.inr k))) =
    ∑ a : J → Bool, (∏ j,law p (a j)) * ∑ b : K → Bool, (∏ k,law p (b k))*f a b := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm,Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change ((∏ j,law p (a j))*(∏ k,law p (b k)))*f a b=_
  ring

/-- An odd run in any Pascal row seeds its entire inverted triangle. This bound
uses the actual independent coin law, without assumptions on the earlier entries. -/
theorem window_bias {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0  ≤  p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (m b r : ℕ) (hw : b+r+1 ≤ m) (odd : ∀ k  ≤  r+1, m.choose (b+k)%2=1) :
    |∫ ω, flag (entry (fun i => C i ω) (m+1+r) (b+r+1)) ∂μ|  ≤  |1-2*p|^count r := by
  classical
  let J := Fin (m+1) × Fin (m+1)
  let K := Fin (r+1)
  let idx : J ⊕ K → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val))
    (fun i : K => (m+1,b+i.val+1))
  have inj : Function.Injective idx := by
    rintro (a|a) (t|t) eq
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
    · have e : a.1.val=m+1 := congrArg Prod.fst eq
      have := a.1.isLt
      omega
    · have e : m+1=t.1.val := congrArg Prod.fst eq
      have := t.1.isLt
      omega
    · have e : b+a.val+1=b+t.val+1 := congrArg Prod.snd eq
      exact congrArg Sum.inr (Fin.ext (by omega))
  let ext (a : J → Bool) (x : ℕ × ℕ) := if hx : x.1 < m+1 ∧ x.2 < m+1 then
    a (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩) else false
  let offset (a : J → Bool) (i : K) := flag (Nat.dist (entry (ext a) m (b+i)) (entry (ext a) m (b+i+1)))
  let f (a : J → Bool) (v : K → Bool) := ∏ i, (offset a i*flip (v i))^(r.choose i)
  have rep (ω : Ω) : flag (entry (fun i => C i ω) (m+1+r) (b+r+1)) =
      f (fun j => C (idx (.inl j)) ω) (fun k => C (idx (.inr k)) ω) := by
    rw [entry_factor _ _ _ _ hw odd]
    have eqrow : row (ext (fun j => C (idx (.inl j)) ω)) m = row (fun i => C i ω) m :=
      row_agrees (fun i j le _ lt => by simp [ext,idx,le,show j ≤ m by omega])
    simp only [f,offset,entry,eqrow,idx,Sum.elim_inr]
    rfl
  simp_rw [rep]
  rw [finite_coin_formula μ p hp hp' (fun j => C (idx j)) (fun _ => hm _) (hi.precomp inj)
    (fun _ => h _) (fun e => f (fun j => e (.inl j)) (fun k => e (.inr k)))]
  change |∑ e : (J ⊕ K) → Bool, (∏ i, law p (e i))*f (fun j => e (.inl j)) (fun k => e (.inr k))|  ≤  _
  rw [mixed_sum]
  let wt (a : J → Bool) := ∏ j, law p (a j)
  have non (a : J → Bool) : 0  ≤  wt a := prod_nonneg (fun i _ => by cases e : a i <;> simp [law] <;> linarith)
  have total : (∑ a, wt a)=1 := by
    dsimp [wt]
    rw [← Fintype.prod_sum (fun (_ : J) (v : Bool) => law p v)]
    simp [Fintype.sum_bool,law]
  calc
    _  ≤  ∑ a : J → Bool, |wt a * ∑ v : K → Bool, (∏ i,law p (v i))*f a v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : J → Bool, wt a * |1-2*p| ^ count r := by
      apply sum_congr rfl
      intro a _
      rw [abs_mul,abs_of_nonneg (non a)]
      exact congrArg (wt a * ·) (abs_coin_product p (offset a) (fun _ => abs_flag _) (fun i : K => r.choose i))
    _ = _ := by rw [← sum_mul,total,one_mul]

end PascalWindowBias
end

section
open Finset
namespace PascalBinary

theorem split_digits (d a b r s : ℕ) (hr : r < 2^d) (hs : s < 2^d) :
    (a*2^d+r).choose (b*2^d+s) ≡ a.choose b * r.choose s [MOD 2] := by
  induction d generalizing r s with
  | zero =>
    have er : r=0 := by simpa using hr
    have es : s=0 := by simpa using hs
    simp [er,es,Nat.ModEq.refl]
  | succ d ih =>
    have half (a x : ℕ) : (a*2^(d+1)+x)/2 = a*2^d+x/2 := by
      rw [pow_succ,←Nat.mul_assoc]
      omega
    have low (a x : ℕ) : (a*2^(d+1)+x)%2 = x%2 := by
      rw [pow_succ,←Nat.mul_assoc]
      omega
    have lt (x : ℕ) (hx : x < 2^(d+1)) : x/2 < 2^d := by rw [pow_succ] at hx; omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=a*2^(d+1)+r) (k:=b*2^(d+1)+s)
    rw [half,half,low,low] at h
    refine h.trans (((ih (r/2) (s/2) (lt _ hr) (lt _ hs)).mul_left _).trans ?_)
    rw [Nat.mul_left_comm]
    exact (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=r) (k:=s)).symm.mul_left _

theorem all_odd (d j : ℕ) (hj : j < 2^d) : (2^d-1).choose j % 2 = 1 := by
  induction d generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    simp [this]
  | succ d ih =>
    have p : 0 < 2^d := by positivity
    rw [pow_succ] at hj ⊢
    have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2^d*2-1) (k:=j)
    have a : (2^d*2-1)%2=1 := by omega
    have b : (2^d*2-1)/2=2^d-1 := by omega
    have c : Nat.choose 1 (j%2) = 1 := by rcases (by omega : j%2=0 ∨ j%2=1) with h|h <;> simp [h]
    rw [a,b,c,one_mul] at e
    exact Eq.trans e (ih (j/2) (by omega))

def digit (r k : ℕ) : ℕ := if Odd (r.choose k) then 1 else 0
def weight (r : ℕ) := ∑ k ∈ range (r+1), digit r k

private theorem split_sum {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ range (2*n),f k = ∑ k ∈ range n,(f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]; abel

private theorem low_digit (r k a b : ℕ) (ha : a < 2) (hb : b < 2) :
    digit (2*r+a) (2*k+b) = if b ≤ a then digit r k else 0 := by
  have h := split_digits 1 r k a b ha hb
  unfold Nat.ModEq at h
  simp only [pow_one,Nat.mul_comm r 2,Nat.mul_comm k 2] at h
  unfold digit
  simp only [Nat.odd_iff]
  rcases (by omega : a=0 ∨ a=1) with e|e <;> subst a <;>
    rcases (by omega : b=0 ∨ b=1) with e|e <;> subst b <;> simp_all

theorem weight_pos (r : ℕ) : 0 < weight r := by
  unfold weight
  apply Finset.sum_pos'
  · intros; omega
  · exact ⟨0,by simp,by simp [digit]⟩

theorem weight_even (r : ℕ) : weight (2*r) = weight r := by
  have zero : digit (2*r) (2*r+1)=0 := by simp [digit,Nat.choose_eq_zero_of_lt]
  have h := split_sum (digit (2*r)) (r+1)
  rw [Nat.mul_succ,Finset.sum_range_succ,zero,add_zero] at h
  have a (k : ℕ) := low_digit r k 0 0 (by decide) (by decide)
  have b (k : ℕ) := low_digit r k 0 1 (by decide) (by decide)
  simp only [Nat.add_zero,le_refl,if_true,show ¬(1≤0) by decide,if_false] at a b
  simpa only [weight,a,b,add_zero] using h

theorem weight_odd (r : ℕ) : weight (2*r+1) = 2 * weight r := by
  have h := split_sum (digit (2*r+1)) (r+1)
  rw [Nat.mul_succ] at h
  have a (k : ℕ) := low_digit r k 1 0 (by decide) (by decide)
  have b (k : ℕ) := low_digit r k 1 1 (by decide) (by decide)
  simp only [Nat.add_zero,zero_le,le_refl,if_true] at a b
  simp_rw [a,b] at h
  rw [Finset.sum_add_distrib] at h
  exact h.trans (Nat.two_mul _).symm

theorem sum_mixing (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) :
    ∑ r ∈ range (2^k), q^weight r ≤ (1+q)^k := by
  induction k with
  | zero =>
    have e : weight 0=1 := by decide
    simpa [e] using h1
  | succ k ih =>
    rw [pow_succ',split_sum]
    calc
      _ ≤ ∑ r ∈ range (2^k), (1+q)*q^weight r := by
        apply sum_le_sum
        intro r _
        rw [weight_even,weight_odd,two_mul,pow_add,add_mul,one_mul]
        have h := pow_le_pow_of_le_one h0 h1 (weight_pos r)
        simp only [pow_one] at h
        exact add_le_add_right (mul_le_mul_of_nonneg_right h (pow_nonneg h0 _)) _
      _ ≤ _ := by rw [← mul_sum,pow_succ']; exact mul_le_mul_of_nonneg_left ih (by linarith)

end PascalBinary
end

section
open Finset PascalBinary
namespace PascalCover

def pattern (R J d : ℕ) :=
  ∀ n < d, ∀ j ≤ n, (R+n).choose (J+j)%2 = n.choose j%2

def block (x : ℕ → ℕ → ℝ) (R J d : ℕ) : ℝ :=
  ∑ n ∈ range d, ∑ j ∈ range (n+1), x (R+n) (J+j)

def hole (x : ℕ → ℕ → ℝ) (R J d : ℕ) : ℝ :=
  ∑ t ∈ range d, ∑ i ∈ range (d-(t+1)), x (R+d+t) (J+t+1+i)

theorem partition (x : ℕ → ℕ → ℝ) (R J d : ℕ) :
    block x R J (2*d) = block x R J d + block x (R+d) J d +
      block x (R+d) (J+d) d + hole x R J d := by
  unfold block hole
  rw [two_mul,sum_range_add]
  simp only [← Nat.add_assoc]
  rw [add_assoc,add_assoc]
  apply congrArg (_ + ·)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have h := mem_range.mp ht
  have eq : d+t+1 = (t+1)+(d-(t+1))+(t+1) := by omega
  conv_lhs => rw [eq,sum_range_add,sum_range_add]
  have eq' : t+1+(d-(t+1))=d := by omega
  simp only [eq',← Nat.add_assoc]
  ring

def bound (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 3*bound q k+(2*(1+q))^k

theorem block_bound (x : ℕ → ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (unit : ∀ n j, x n j ≤ 1)
    (seed : ∀ m b r : ℕ, b+r+1 ≤ m → (∀ i ≤ r+1, m.choose (b+i)%2=1) →
      x (m+1+r) (b+r+1) ≤ q^weight r)
    (k R J : ℕ) (valid : J ≤ R) (pat : pattern R J (2^k)) :
    block x R J (2^k) ≤ bound q k := by
  induction k generalizing R J with
  | zero => simpa [block,bound] using unit R J
  | succ k ih =>
    let d := 2^k
    have hd : 0 < d := by dsimp [d]; positivity
    have dim : 2^(k+1)=2*d := pow_succ' ..
    rw [dim] at pat ⊢
    have left : pattern R J d := fun n hn j hj => pat n (by omega) j hj
    have lower (a : ℕ) (ha : a ≤ 1) : pattern (R+d) (J+a*d) d := by
      intro t ht j hj
      have u := pat (d+t) (by omega) (a*d+j) (by nlinarith)
      have s := split_digits k 1 a t j ht (by omega)
      have one : Nat.choose 1 a = 1 := by rcases (by omega : a=0 ∨ a=1) with h|h <;> simp [h]
      simp only [one_mul,one] at s
      simpa only [Nat.add_assoc,d] using u.trans (show (d+t).choose (a*d+j)%2=t.choose j%2 from s)
    have low0 : pattern (R+d) J d := by simpa using lower 0 (by decide)
    have low1 : pattern (R+d) (J+d) d := by simpa using lower 1 (by decide)
    have center : hole x R J d ≤ (2*(1+q))^k := by
      unfold hole
      calc
        _ ≤ ∑ t ∈ range d, (d:ℝ)*q^weight t := by
          apply sum_le_sum
          intro t ht
          have tlt := mem_range.mp ht
          calc
            _ ≤ ∑ _i ∈ range (d-(t+1)), q^weight t := by
              apply sum_le_sum
              intro i hi
              have ilt := mem_range.mp hi
              have s := seed (R+(d-1)) (J+i) t (by omega) (by
                intro h hh
                have one := all_odd k (i+h) (by change i+h < d; omega)
                have p := pat (d-1) (by omega) (i+h) (by omega)
                simpa only [Nat.add_assoc,d] using p.trans one)
              rw [show R+d+t=R+(d-1)+1+t by omega, show J+t+1+i=J+i+t+1 by omega]
              exact s
            _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul,card_range]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d (t+1)) (pow_nonneg hq _)
        _ ≤ _ := by
          rw [← mul_sum,mul_pow]
          simp only [d,Nat.cast_pow,Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (sum_mixing q hq hq' k) (by positivity)
    have a := ih R J valid left
    have b := ih (R+d) J (by omega) low0
    have c := ih (R+d) (J+d) (by omega) low1
    rw [partition,bound]
    linarith

theorem bound_exp (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    bound q k ≤ (k+1 : ℝ)*(max 3 (2*(1+q)))^k := by
  let z : ℝ := max 3 (2*(1+q))
  have hz : 3 ≤ z := le_max_left ..
  have hw : 2*(1+q) ≤ z := le_max_right ..
  induction k with
  | zero => simp [bound]
  | succ k ih =>
    change bound q (k+1) ≤ _*z^(k+1)
    change bound q k ≤ _*z^k at ih
    rw [bound,pow_succ,Nat.cast_succ]
    have a := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1+q)) hw k
    have b : 0 ≤ z^k := pow_nonneg (by linarith) _
    have c := mul_le_mul_of_nonneg_left hz (show 0 ≤ ((k:ℝ)+1+1)*z^k by positivity)
    nlinarith

end PascalCover
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias
open scoped Topology
namespace PascalDensity

noncomputable def area (N : ℕ) : ℝ := (N:ℝ)*(N+1)/2

theorem area_nonneg (N : ℕ) : 0 ≤ area N := by unfold area; positivity

theorem vanish (A : ℕ → ℝ) (non : ∀ N, 0 ≤ A N) (mono : Monotone A)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z < 4)
    (h : ∀ k : ℕ, A (2^k) ≤ (k+1:ℝ)*z^k) :
    Tendsto (fun N => A N / area N) atTop (𝓝 0) := by
  have hq : 0 ≤ z/4 := by positivity
  have hq' : z/4 < 1 := by linarith
  have tend : Tendsto (fun k : ℕ => 8*((k+1:ℝ)*(z/4)^k)) atTop (𝓝 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one hq hq'
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
    simpa only [add_mul,one_mul,add_zero,mul_zero] using (a.add b).const_mul 8
  rw [Metric.tendsto_atTop] at tend ⊢
  intro e he
  obtain ⟨K,hK⟩ := tend e he
  refine ⟨2^K, fun N hN => ?_⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2^K) hN
  let k := Nat.log 2 N + 1
  have hk : K ≤ k := by have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN; dsimp [k]; omega
  have a : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have b : 2^k ≤ 2*N := by
    dsimp [k]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have b' : (2:ℝ)^k ≤ 2*(N:ℝ) := by exact_mod_cast b
  have four : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have den : (4:ℝ)^k ≤ 8*area N := by
    rw [four]; unfold area; nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 2^k) b']
  have small := hK k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (non N) (area_nonneg N))]
  apply lt_of_le_of_lt _ small
  have pos : 0 < area N := by unfold area; positivity
  rw [div_le_iff₀ pos]
  have top := (mono a).trans (h k)
  have m := mul_le_mul_of_nonneg_left den (show 0 ≤ (k+1:ℝ)*(z/4)^k by positivity)
  rw [div_pow] at m ⊢
  have cancel : ((k+1:ℝ)*(z^k/4^k))*4^k=(k+1:ℝ)*z^k := by field_simp
  rw [cancel] at m
  nlinarith only [top,m]

theorem count_weight (r : ℕ) : count r = weight r := by
  unfold count weight digit
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem abs_mean_flag {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => block (fun n j => |∫ ω, flag (entry (fun i => C i ω) n j) ∂μ|) 0 0 N / area N)
      atTop (𝓝 0) := by
  let x (n j : ℕ) := |∫ ω, flag (entry (fun i => C i ω) n j) ∂μ|
  let q := |1-2*p|
  have hq : 0 ≤ q := abs_nonneg _
  have hq' : q < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have bx (n j : ℕ) : x n j ≤ 1 := by
    apply abs_integral_le_integral_abs.trans
    simp only [abs_flag,integral_const,probReal_univ,smul_eq_mul,one_mul,le_refl]
  have non (N : ℕ) : 0 ≤ block x 0 0 N := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have mono : Monotone (block x 0 0) := fun _ _ hn =>
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  apply vanish _ non mono (max 3 (2*(1+q))) ((by norm_num : (0:ℝ) ≤ 3).trans (le_max_left ..)) (max_lt (by norm_num) (by linarith))
  intro k
  refine (block_bound x q hq hq'.le bx ?_ k 0 0 (by decide) (by intro n hn j hj; simp)).trans (bound_exp _ hq k)
  intro m b r subrun odd
  rw [← count_weight]
  exact window_bias μ p hp.le hp'.le C hm hi h m b r subrun odd

end PascalDensity
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias PascalDensity OMA.S_mo_479618
open PascalFiniteLaw (row_agrees)
open scoped Topology
namespace PascalResidues

theorem integrable_row {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n : ℕ) (f : List ℕ → ℝ) :
    Integrable (fun ω => f (row (fun i => C i ω) n)) μ := by
  let J := Fin (n+1) × Fin (n+1)
  let H (ω : Ω) (j : J) := C (j.1.val,j.2.val) ω
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let F (e : J → Bool) := f (row (ext e) n)
  have hH : Measurable H := measurable_pi_lambda _ (fun _ => hm _)
  have hF : Integrable F (μ.map H) := .of_finite
  apply (hF.comp_aemeasurable hH.aemeasurable).congr
  refine .of_forall fun ω => congrArg f (row_agrees ?_)
  intro i j le _ lt
  simp [ext,H,le,show j ≤ n by omega]

theorem block_ones (N : ℕ) : block (fun _ _ => 1) 0 0 N = area N := by
  induction N with
  | zero => simp [block,area]
  | succ N ih =>
    unfold block at ih ⊢
    rw [sum_range_succ,ih]
    simp [area]
    ring

theorem weight_sum (k : ℕ) : ∑ n ∈ range (2^k), weight n = 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have split (f : ℕ → ℕ) (n : ℕ) :
        ∑ j ∈ range (2*n), f j = ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
      induction n with
      | zero => simp
      | succ n h => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,h,sum_range_succ]; omega
    rw [pow_succ',split]
    simp only [weight_even,weight_odd,sum_add_distrib,← mul_sum,ih,pow_succ]
    ring

theorem odd_density :
    Tendsto (fun N => block (fun n j => (digit n j:ℝ)) 0 0 N / area N) atTop (𝓝 0) := by
  let A (N : ℕ) := block (fun n j => (digit n j:ℝ)) 0 0 N
  have eq (N : ℕ) : A N = (∑ n ∈ range N, weight n : ℕ) := by simp [A,block,weight]
  have non (n : ℕ) : 0 ≤ A n := by rw [eq]; positivity
  have mono : Monotone A := by
    intro m n h
    rw [eq,eq]
    exact_mod_cast sum_le_sum_of_subset (f:=weight) (range_mono h)
  apply vanish A non mono 3 (by norm_num) (by norm_num)
  intro k
  rw [eq,weight_sum,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith [show 0 ≤ (k:ℝ)*3^k by positivity]

def indicator (r n : ℕ) : ℝ := if n%4=r then 1 else 0

theorem residue_density {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (r : ℕ) (hr : r=0 ∨ r=2) :
    Tendsto (fun N => block (fun n j => ∫ ω, indicator r (entry (fun i => C i ω) n j) ∂μ) 0 0 N / area N)
      atTop (𝓝 (1/2)) := by
  let D (n j : ℕ) := ∫ ω, indicator r (entry (fun i => C i ω) n j) ∂μ
  let X (n j : ℕ) := ∫ ω, flag (entry (fun i => C i ω) n j) ∂μ
  have intX (n j : ℕ) : Integrable (fun ω => flag (entry (fun i => C i ω) n j)) μ := integrable_row μ C hm n (fun l => flag (l.getD j 0))
  have point (n j : ℕ) (hj : j ≤ n) : |D n j-1/2| ≤ |X n j|/2 + digit n j := by
    by_cases odd : Odd (n.choose j)
    · have zero : D n j=0 := by
        have eq (ω : Ω) : indicator r (entry (fun i => C i ω) n j)=0 := by
          have a := (entry_parity (fun i => C i ω) n j hj).trans (Nat.odd_iff.mp odd)
          unfold indicator
          split <;> (first | rfl | (exfalso; rcases hr with h|h <;> omega))
        simp [D, eq]
      rw [zero]
      simp [digit,odd]
      linarith [abs_nonneg (X n j)]
    · have even (ω : Ω) : entry (fun i => C i ω) n j % 2 = 0 := by
        have h := entry_parity (fun i => C i ω) n j hj
        rw [Nat.odd_iff] at odd
        omega
      have eq (ω : Ω) : indicator r (entry (fun i => C i ω) n j) =
          (1 + (if r=0 then (1:ℝ) else -1)*flag (entry (fun i => C i ω) n j))/2 := by
        have := even ω
        rcases hr with h|h <;> subst r <;> unfold indicator flag <;>
          split_ifs <;> first | (exfalso; omega) | norm_num
      have dex : D n j = (1 + (if r=0 then (1:ℝ) else -1)*X n j)/2 := by
        simp only [D,X,eq,integral_div,integral_add (integrable_const _) ((intX n j).const_mul _),
          integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul]
      rw [dex]
      simp only [digit,if_neg odd,Nat.cast_zero,add_zero]
      rw [show (1+(if r=0 then (1:ℝ) else -1)*X n j)/2-1/2=(if r=0 then (1:ℝ) else -1)*X n j/2 by ring,
        abs_div,abs_mul]
      split <;> norm_num
  have global (N : ℕ) : |block D 0 0 N-area N/2| ≤
      block (fun n j => |X n j|) 0 0 N / 2 + block (fun n j => (digit n j:ℝ)) 0 0 N := by
    rw [← block_ones]
    unfold block
    simp only [Nat.zero_add,sum_div,← sum_sub_distrib,← sum_add_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n _
    apply (abs_sum_le_sum_abs ..).trans
    exact sum_le_sum fun j hj => point n j (by have := mem_range.mp hj; omega)
  have t := ((abs_mean_flag μ p hp hp' C hm hi h).div_const 2).add odd_density
  rw [Metric.tendsto_atTop] at t ⊢
  intro e he
  obtain ⟨K,hK⟩ := t e he
  refine ⟨max 1 K, fun N hn => ?_⟩
  have hn' : 0 < N := by omega
  have pos : 0 < area N := by unfold area; positivity
  have small := hK N (by omega)
  simp only [zero_div,zero_add,Real.dist_eq,sub_zero] at small
  rw [Real.dist_eq]
  change |block D 0 0 N/area N-1/2| < e
  rw [show block D 0 0 N/area N-1/2=(block D 0 0 N-area N/2)/area N by field_simp <;> ring,
    abs_div,abs_of_pos pos]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (global N) pos.le)
  apply lt_of_le_of_lt _ small
  apply le_abs.mpr (Or.inl ?_)
  dsimp [X]
  ring_nf
  exact le_rfl

end PascalResidues
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias PascalDensity PascalResidues OMA.S_mo_479618
open PascalFiniteLaw (row_agrees past_future_nonneg)
namespace PascalParentLaw

theorem fresh {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n j : ℕ)
    (f : List ℕ → Bool → ℝ)
    (good : ∀ c, 0 ≤ p * f (row c n) true + (1-p)*f (row c n) false) :
    0 ≤ ∫ ω, f (row (fun i => C i ω) n) (C (n+1,j+1) ω) ∂μ := by
  let J := Fin (n+1) × Fin (n+1)
  let idx : J ⊕ Unit → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val)) (fun _ => (n+1,j+1))
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    · have h : a.1.val=n+1 := congrArg Prod.fst e
      have := a.1.isLt
      omega
    · have h : n+1=b.1.val := congrArg Prod.fst e
      have := b.1.isLt
      omega
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let g (a : J → Bool) (v : Unit → Bool) := f (row (ext a) n) (v ())
  have good' (a : J → Bool) : 0 ≤ ∑ v : Unit → Bool, (∏ i, if v i then p else 1-p)*g a v := by
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm,Fintype.sum_bool]
    simpa [g,Fintype.prod_unique,Equiv.funUnique] using good (ext a)
  have hv := past_future_nonneg μ p hp hp' (fun i => C (idx i)) (fun _ => hm _)
    (hi.precomp inj) (fun _ => h _) g good'
  have eq (ω : Ω) : row (ext (fun j => C (idx (.inl j)) ω)) n = row (fun i => C i ω) n := by
    apply row_agrees
    intro i j le _ lt
    simp [ext,idx,le,show j ≤ n by omega]
  simpa only [g,eq,idx,Sum.elim_inr] using hv

private theorem child_bound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (a b : ℕ) :
    let z (s : Bool) := combine s a b
    let err := (if Odd a then (1:ℝ) else 0)+(if Odd b then (1:ℝ) else 0)
    let f (s : Bool) := (z s : ℝ) - p*((a:ℝ)+b) - (1-p)*(1-flag (z s)-2*err)
    0 ≤ p*f true + (1-p)*f false := by
  dsimp only
  let y := Nat.dist a b
  let err := (if Odd a then (1:ℝ) else 0)+(if Odd b then (1:ℝ) else 0)
  have hdist : 1-flag y ≤ (y:ℝ) := by
    unfold flag
    split_ifs with h
    · simp
    · norm_num
      exact_mod_cast (by omega : 2 ≤ y)
  have gap : flag y ≤ flag (a+b) + 2*err := by
    by_cases ha : Odd a
    · have h1 := abs_le.mp (abs_flag y).le
      have h2 := abs_le.mp (abs_flag (a+b)).le
      simp only [err,if_pos ha]
      split <;> linarith
    · by_cases hb : Odd b
      · have h1 := abs_le.mp (abs_flag y).le
        have h2 := abs_le.mp (abs_flag (a+b)).le
        simp [err,ha,hb]; linarith
      · have ea : a%2=0 := by rw [Nat.odd_iff] at ha; omega
        have eb : b%2=0 := by rw [Nat.odd_iff] at hb; omega
        have u := (even_step false ea eb).2.trans ((even_step true ea eb).2.symm)
        simpa [err,ha,hb,y,combine] using u.le
  have enn : 0 ≤ err := by dsimp [err]; split <;> split <;> norm_num
  have hdiff : 1-(p*flag (a+b)+(1-p)*flag y)-2*err ≤ (y:ℝ) := by
    nlinarith only [hdist,mul_nonneg hp (sub_nonneg.mpr gap),mul_nonneg (sub_nonneg.mpr hp') enn]
  simp only [combine,if_true,Bool.false_eq_true,if_false,Nat.cast_add]
  change 0 ≤ p*(((a:ℝ)+b)-p*(a+b)-(1-p)*(1-flag (a+b)-2*err))+
    (1-p)*((y:ℝ)-p*(a+b)-(1-p)*(1-flag y-2*err))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hdiff)]

noncomputable def expect {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℕ × ℕ → Ω → Bool) (f : ℕ → ℝ) (n j : ℕ) :=
  ∫ ω, f (entry (fun i => C i ω) n j) ∂μ

theorem local_mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n j : ℕ) (hj : j < n) :
    p*(expect μ C Nat.cast n j + expect μ C Nat.cast n (j+1)) +
      (1-p)*(1-|expect μ C flag (n+1) (j+1)|-2*((digit n j:ℝ)+digit n (j+1))) ≤
      expect μ C Nat.cast (n+1) (j+1) := by
  let err := (digit n j:ℝ)+digit n (j+1)
  let f (l : List ℕ) (s : Bool) :=
    let a := l.getD j 0
    let b := l.getD (j+1) 0
    let z := combine s a b
    (z:ℝ)-p*((a:ℝ)+b)-(1-p)*(1-flag z-2*err)
  have good (c : ℕ × ℕ → Bool) : 0 ≤ p*f (row c n) true +(1-p)*f (row c n) false := by
    have parity (k : ℕ) (hk : k ≤ n) : Odd ((row c n).getD k 0) ↔ Odd (n.choose k) := by
      simp only [Nat.odd_iff]
      rw [← entry_parity c n k hk,entry]
    have hb := child_bound p hp hp' ((row c n).getD j 0) ((row c n).getD (j+1) 0)
    simpa only [f,err,digit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,parity j hj.le,parity (j+1) hj] using hb
  have hv := fresh μ p hp hp' C hm hi h n j f good
  let V (n j : ℕ) (ω : Ω) := entry (fun i => C i ω) n j
  have int (g : ℕ → ℝ) (n j : ℕ) : Integrable (fun ω => g (V n j ω)) μ :=
    integrable_row μ C hm n (fun l => g (l.getD j 0))
  have iA := int Nat.cast n j
  have iB := int Nat.cast n (j+1)
  have iZ := int Nat.cast (n+1) (j+1)
  have iF := int flag (n+1) (j+1)
  have eq (ω : Ω) : f (row (fun i => C i ω) n) (C (n+1,j+1) ω) =
      (V (n+1) (j+1) ω:ℝ) - p*((V n j ω:ℝ)+V n (j+1) ω) -
      (1-p)*(1-flag (V (n+1) (j+1) ω)-2*err) := by
    simp only [V,entry_inner _ hj]
    rfl
  simp_rw [eq] at hv
  rw [integral_sub,integral_sub,integral_const_mul,integral_add,integral_const_mul,
    integral_sub,integral_sub,integral_const,integral_const] at hv
  · simp only [probReal_univ,smul_eq_mul,one_mul] at hv
    unfold expect
    dsimp only [V,err] at hv
    have e := le_abs_self (expect μ C flag (n+1) (j+1))
    unfold expect at e
    nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr e)]
  all_goals first | assumption | fun_prop (disch := assumption)

end PascalParentLaw
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias PascalDensity PascalResidues PascalParentLaw OMA.S_mo_479618
namespace PascalMass

noncomputable def line (x : ℕ → ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), x n j

theorem blocks (x : ℕ → ℕ → ℝ) (N : ℕ) : block x 0 0 N = ∑ n ∈ range N, line x n := by simp [line,block]

theorem pair_sum (x : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (x j+x (j+1)) = 2*(∑ j ∈ range (n+1), x j) - x 0 - x n := by
  rw [sum_add_distrib]
  have a := sum_range_succ x n
  have b := sum_range_succ' x n
  linarith

theorem interior_sum (x : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, x (j+1) = (∑ j ∈ range (n+2), x j)-x 0-x (n+1) := by
  rw [sum_range_succ,sum_range_succ' x n]
  ring

theorem prefix_mass (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (E X : ℕ → ℕ → ℝ)
    (left : ∀ n, E n 0=1) (right : ∀ n, E n n=1)
    (loc : ∀ n j, j < n →
      p*(E n j+E n (j+1))+(1-p)*(1-|X (n+1) (j+1)|-2*((digit n j:ℝ)+digit n (j+1))) ≤ E (n+1) (j+1))
    (N : ℕ) :
    2*p*block E 0 0 N + (1-p)*(area (N+1) - block (fun n j => |X n j|) 0 0 (N+1) -
      4*block (fun n j => (digit n j:ℝ)) 0 0 (N+1)) ≤ block E 0 0 (N+1) := by
  let Z (n j : ℕ) := (digit n j:ℝ)
  let F (n j : ℕ) := |X n j|
  have rr (n : ℕ) : 2*p*line E n+(1-p)*((n:ℝ)+2-line F (n+1)-4*line Z n) ≤ line E (n+1) := by
    have hl := sum_le_sum (s:=range n) fun j hj => loc n j (mem_range.mp hj)
    change ∑ j ∈ range n, (p*(E n j+E n (j+1))+(1-p)*(1-F (n+1) (j+1)-2*(Z n j+Z n (j+1)))) ≤ _ at hl
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,sum_sub_distrib,←mul_sum,
      pair_sum,pair_sum,interior_sum,interior_sum] at hl
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,left,right] at hl
    have a : 0 ≤ F (n+1) 0 := abs_nonneg _
    have b : 0 ≤ F (n+1) (n+1) := abs_nonneg _
    have c : 0 ≤ Z n 0 := Nat.cast_nonneg _
    have d : 0 ≤ Z n n := Nat.cast_nonneg _
    unfold line
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hp') a,mul_nonneg (sub_nonneg.mpr hp') b,
      mul_nonneg (sub_nonneg.mpr hp') c,mul_nonneg (sub_nonneg.mpr hp') d]
  have sum := sum_le_sum (s:=range N) fun n _ => rr n
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at sum
  have shift (g : ℕ → ℝ) : ∑ i ∈ range N, g (i+1) = ∑ i ∈ range (N+1),g i - g 0 := by
    rw [sum_range_succ']; ring
  have cnt : ∑ i ∈ range N, ((i:ℝ)+2) = area (N+1)-1 := by
    have w (n : ℕ) : line (fun _ _ => 1) (n+1) = (n:ℝ)+2 := by simp [line]; ring
    simp_rw [← w,shift,← blocks,block_ones]
    simp [line]
  rw [shift (line F),shift (line E)] at sum
  have first : line E 0=1 := by simp [line,left]
  have ff : 0 ≤ line F 0 := sum_nonneg (fun _ _ => abs_nonneg _)
  have zz : 0 ≤ line Z N := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  change 2*p*block E 0 0 N+(1-p)*(area (N+1)-block F 0 0 (N+1)-4*block Z 0 0 (N+1)) ≤ block E 0 0 (N+1)
  simp_rw [blocks]
  rw [sum_range_succ (line Z)]
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at cnt
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  rw [first] at sum
  nlinarith only [sum,cnt,mul_nonneg (sub_nonneg.mpr hp') ff,mul_nonneg (sub_nonneg.mpr hp') zz,hp]

theorem block_mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (N : ℕ) :
    (∫ ω, mean (fun i => C i ω) N ∂μ) = block (expect μ C Nat.cast) 0 0 N / area N := by
  have row_sum (c : ℕ × ℕ → Bool) (n : ℕ) : ((row c n).sum:ℝ) = ∑ j ∈ range (n+1), (entry c n j:ℝ) := by
    have eq := row_length c n
    simp only [entry,← Nat.cast_sum]
    congr 1
    rw [← eq,← Fin.sum_univ_eq_sum_range,← Fin.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getD_eq_getElem _ _ hi]
  unfold mean area block PascalParentLaw.expect
  simp only [integral_div,integral_finsetSum _ (fun n _ => integrable_row μ C hm n (fun l => (l.sum:ℝ))),Nat.zero_add]
  congr 1
  apply sum_congr rfl
  intro n _
  have inte (j : ℕ) : Integrable (fun ω => (entry (fun i => C i ω) n j:ℝ)) μ := integrable_row μ C hm n (fun l => (l.getD j 0:ℝ))
  rw [← integral_finsetSum _ (fun j _ => inte j)]
  exact integral_congr_ae (.of_forall (fun ω => row_sum (fun i => C i ω) n))

end PascalMass
end

section
open Filter PascalDensity
open scoped Topology
namespace PascalAffine

def Lower (M : ℕ → ℝ) (c : ℝ) := ∀ t < c, ∀ᶠ n in atTop, t ≤ M n

theorem area_ratio : Tendsto (fun n => area n / area (n+1)) atTop (𝓝 1) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have t := tendsto_const_nhds (x:=1) |>.sub (h.const_mul 2)
  simp only [mul_zero,sub_zero] at t
  apply t.congr
  intro n
  unfold area
  push_cast
  have a : (n:ℝ)+1 ≠ 0 := by positivity
  have b : (n:ℝ)+1+1 ≠ 0 := by positivity
  field_simp
  ring

theorem consequence (M err : ℕ → ℝ) (p : ℝ) (hp : 0 < p) (hp' : 2*p < 1)
    (non : ∀ n, 0 ≤ M n) (defect : Tendsto err atTop (𝓝 0))
    (step : ∀ n, 2*p*(area n / area (n+1))*M n + (1-p)*(1-err (n+1)) ≤ M (n+1)) :
    Lower M ((1-p)/(1-2*p)) := by
  let c := (1-p)/(1-2*p)
  have hr : 0 < 2*p := by linarith
  have base : Lower M 0 := fun t ht => .of_forall fun n => ht.le.trans (non n)
  have bump (u : ℝ) (hu : Lower M u) : Lower M (2*p*u+1-p) := by
    intro t ht
    have lt : (t-(1-p))/(2*p) < u := (div_lt_iff₀ hr).mpr (by linarith)
    obtain ⟨v,hv,vu⟩ := exists_between lt
    have strict : t < 2*p*v+1-p := by have := (div_lt_iff₀ hr).mp hv; linarith
    have d := (tendsto_add_atTop_iff_nat 1).2 defect
    have a := (area_ratio.const_mul (2*p)).mul_const v
    have b := (tendsto_const_nhds (x:=1) |>.sub d).const_mul (1-p)
    have lim := a.add b
    simp only [mul_one,sub_zero] at lim
    have eventual : ∀ᶠ n : ℕ in atTop, t < 2*p*(area n / area (n+1))*v+(1-p)*(1-err (n+1)) := lim (Ioi_mem_nhds (show t < 2*p*v+(1-p) by linarith))
    obtain ⟨K,hK⟩ := eventually_atTop.mp (eventual.and (hu v vu))
    apply eventually_atTop.mpr
    refine ⟨K+1,?_⟩
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨v1,v2⟩ := hK m (by omega)
    have pos : 0 ≤ 2*p*(area m/area (m+1)) := mul_nonneg hr.le (div_nonneg (area_nonneg _) (area_nonneg _))
    exact v1.le.trans ((add_le_add_left (mul_le_mul_of_nonneg_left v2 pos) _).trans (step m))
  have fixed : c*(1-2*p)=1-p := div_mul_cancel₀ _ (by linarith)
  have iter (k : ℕ) : Lower M (c*(1-(2*p)^k)) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      convert bump _ ih using 1
      rw [pow_succ]
      nlinarith only [fixed]
  have pow := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hp'
  have lim := (tendsto_const_nhds (x:=1) |>.sub pow).const_mul c
  simp only [sub_zero,mul_one] at lim
  intro t ht
  have eventual : ∀ᶠ k : ℕ in atTop, t < c*(1-(2*p)^k) := lim (Ioi_mem_nhds ht)
  obtain ⟨k,hk⟩ := eventual.exists
  exact iter k t hk

end PascalAffine
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias PascalDensity PascalResidues PascalParentLaw PascalMass PascalAffine OMA.S_mo_479618
open scoped Topology
namespace PascalSmallBias

/-- For every fixed bias between zero and one half, every threshold strictly
below (1-p)/(1-2p) is eventually exceeded by the expected prefix mean. -/
theorem lower_mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1/2) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    ∀ t < (1-p)/(1-2*p), ∀ᶠ N : ℕ in atTop, t ≤ ∫ ω, mean (fun i => C i ω) N ∂μ := by
  let E := PascalParentLaw.expect μ C (fun n => (n:ℝ))
  let X := PascalParentLaw.expect μ C flag
  let A := block E 0 0
  let F := block (fun n j => |X n j|) 0 0
  let Z := block (fun n j => (digit n j:ℝ)) 0 0
  let M (N : ℕ) := A N/area N
  let err (N : ℕ) := F N/area N+4*(Z N/area N)
  have hp1 : p < 1 := by linarith
  have lim : Tendsto err atTop (𝓝 0) := by
    simpa only [err,F,X,Z,PascalParentLaw.expect,add_zero,mul_zero] using (abs_mean_flag μ p hp hp1 C hm hi h).add (odd_density.const_mul 4)
  have nn (n : ℕ) : 0 ≤ M n := div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => Nat.cast_nonneg _) (area_nonneg n)
  have l (n : ℕ) : E n 0=1 := by simp only [E,PascalParentLaw.expect,entry,left_edge,Nat.cast_one,integral_const,probReal_univ,smul_eq_mul,one_mul]
  have r (n : ℕ) : E n n=1 := by simp only [E,PascalParentLaw.expect,entry,right_edge,Nat.cast_one,integral_const,probReal_univ,smul_eq_mul,one_mul]
  have step (n : ℕ) : 2*p*(area n / area (n+1))*M n+(1-p)*(1-err (n+1)) ≤ M (n+1) := by
    have b := prefix_mass p hp.le hp1.le E X l r (local_mean μ p hp.le hp1.le C hm hi h) n
    change 2*p*A n+(1-p)*(area (n+1)-F (n+1)-4*Z (n+1)) ≤ A (n+1) at b
    have pos : 0 < area (n+1) := by unfold area; push_cast; positivity
    have cancel : (area n /area (n+1))*M n = A n/area (n+1) := by
      by_cases eq : n=0
      · subst n; simp [M,A,block,area]
      · have hn := Nat.pos_of_ne_zero eq
        have pos' : 0 < area n := by unfold area; positivity
        dsimp only [M]
        field_simp
    rw [mul_assoc (2*p),cancel]
    dsimp only [err,M]
    have hdiv := div_le_div_of_nonneg_right b pos.le
    calc
      _ = (2*p*A n+(1-p)*(area (n+1)-F (n+1)-4*Z (n+1)))/area (n+1) := by field_simp <;> ring
      _ ≤ _ := hdiv
  have it := consequence M err p hp (by linarith) nn lim step
  intro t ht
  filter_upwards [it t ht] with n hN
  rw [block_mean μ C hm]
  exact hN

end PascalSmallBias
end

section
open Filter Finset MeasureTheory ProbabilityTheory OMA.S_mo_479618 PascalParityWindow PascalResidues
open PascalFiniteLaw (past_future_nonneg row_agrees)
open scoped Topology
namespace PascalDrift

def advance (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) := List.ofFn fun j : Fin (n+2) =>
  if j.val=0 ∨ j.val=n+1 then 1 else combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)

noncomputable def hits (n : ℕ) (l : List ℕ) : ℝ := ∑ j ∈ range (n+1), if l.getD j 0 % 4=2 then (1:ℝ) else 0

theorem transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (n : ℕ) (g : List ℕ → List ℕ → ℝ)
    (good : ∀ l : List ℕ, l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
      (∀ j ≤ n, l.getD j 0 % 2 = n.choose j % 2) →
      0 ≤ ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p)*g l (advance n l s)) :
    0 ≤ ∫ ω, g (row (fun i => C i ω) n) (row (fun i => C i ω) (n+1)) ∂μ := by
  let J := Fin (n+1) × Fin (n+1)
  let K := Fin (n+2)
  let idx : J ⊕ K → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val)) (fun j : K => (n+1,j.val))
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    · have eq : a.1.val=n+1 := congrArg Prod.fst e
      have := a.1.isLt
      omega
    · have eq : n+1=b.1.val := congrArg Prod.fst e
      have := b.1.isLt
      omega
    · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd e))
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let f (a : J → Bool) (s : K → Bool) := g (row (ext a) n) (advance n (row (ext a) n) s)
  have hv := past_future_nonneg μ p hp hp' (fun i => C (idx i)) (fun _ => hm _)
    (hi.precomp inj) (fun _ => h _) f (fun a => good _ (row_length ..) (left_edge ..) (right_edge ..) (fun j hj => entry_parity _ n j hj))
  have eq (ω : Ω) : row (ext (fun j => C (idx (.inl j)) ω)) n = row (fun i => C i ω) n := by
    apply row_agrees
    intro i j le _ lt
    simp [ext,idx,le,show j ≤ n by omega]
  simp only [f,eq] at hv
  exact hv

end PascalDrift
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalDrift PascalCoinSpectrum PascalParityWindow PascalResidues OMA.S_mo_479618
namespace PascalTails

def mark (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem norm_weights {J : Type} [Fintype J] [DecidableEq J] (p : ℝ) :
    (∑ s : J → Bool, ∏ i, law p (s i))=1 := by
  rw [← Fintype.prod_sum (fun (_ : J) (b : Bool) => law p b)]
  simp [law]

theorem selected_weight {J : Type} [Fintype J] [DecidableEq J] (p : ℝ) (i : J) :
    (∑ s : J → Bool, (∏ j, law p (s j))*mark (s i=true))=p := by
  classical
  let u (j : J) (b : Bool) := if j=i then mark (b=true) else 1
  have product (s : J → Bool) : (∏ j, u j (s j)) = mark (s i=true) := by simp [u]
  have term (j : J) : (∑ b : Bool, law p b*u j b) = if j=i then p else 1 := by
    rw [Fintype.sum_bool]
    by_cases e : j=i <;> simp [law,u,mark,e]
  simp_rw [← product,←prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => law p b*u j b)]
  simp_rw [term]
  simp

theorem one_head {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (n : ℕ) (P Q : List ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (seed : ∀ l, P l → ∃ i : Fin (n+2), ∀ s, s i=true → Q (advance n l s)) :
    p*(∫ ω, mark (P (row (fun i => C i ω) n)) ∂μ) ≤
      ∫ ω, mark (Q (row (fun i => C i ω) (n+1))) ∂μ := by
  let g (a b : List ℕ) := mark (Q b)-p*mark (P a)
  have hv := transfer μ p hp hp' C hm hi h n g (by
    intro l _ _ _ _
    let wt (s : Fin (n+2) → Bool) := ∏ j, law p (s j)
    have non (s : Fin (n+2) → Bool) : 0 ≤ wt s := prod_nonneg (fun j _ => by cases e : s j <;> simp [law] <;> linarith)
    change 0 ≤ ∑ s, wt s*(mark (Q (advance n l s))-p*mark (P l))
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    rw [show (∑ s,wt s)=1 from norm_weights p,one_mul,sub_nonneg]
    by_cases yes : P l
    · obtain ⟨i,hh⟩ := seed l yes
      simp only [mark,if_pos yes,mul_one]
      apply (selected_weight p i).symm.le.trans
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (non s)
      by_cases e : s i=true
      · simp [mark,e,hh s e]
      · simp only [mark,if_neg e]; split <;> norm_num
    · simp only [mark,if_neg yes,mul_zero]
      exact sum_nonneg fun s _ => mul_nonneg (non s) (by split <;> norm_num))
  have a := integrable_row μ C hm n (fun l => mark (P l))
  have b := integrable_row μ C hm (n+1) (fun l => mark (Q l))
  dsimp only [g] at hv
  rw [integral_sub b (a.const_mul p),integral_const_mul] at hv
  linarith

private theorem inside (n j : ℕ) (h : 0 < j ∧ j < n+1) (l : List ℕ) (s : Fin (n+2) → Bool) :
    (advance n l s).getD j 0 = combine (s ⟨j,by omega⟩) (l.getD (j-1) 0) (l.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [advance]; omega)]
  simp only [advance,List.getElem_ofFn,show ¬(j=0 ∨ j=n+1) by omega,if_false]

theorem diamond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n j t : ℕ)
    (hj : 0 < j) (hj' : j < n) :
    p^2*(∫ ω, mark (t ≤ entry (fun i => C i ω) n j) ∂μ) ≤
      ∫ ω, mark (2*t ≤ entry (fun i => C i ω) (n+2) (j+1)) ∂μ := by
  let P (l : List ℕ) := t ≤ l.getD j 0
  let Q (l : List ℕ) := 2*t ≤ l.getD j 0+l.getD (j+1) 0
  let R (l : List ℕ) := 2*t ≤ l.getD (j+1) 0
  let _ : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  let _ : DecidablePred Q := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  let _ : DecidablePred R := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  have first := one_head μ p hp hp' C hm hi h n P Q (by
    intro l hl
    change t ≤ l.getD j 0 at hl
    by_cases side : l.getD (j-1) 0 ≤ l.getD (j+1) 0
    · refine ⟨⟨j+1,by omega⟩,fun s hs => ?_⟩
      dsimp only [Q]
      rw [inside n j (by omega),inside n (j+1) (by omega),hs]
      cases s ⟨j,by omega⟩ <;> simp only [combine,Nat.dist,Bool.false_eq_true,if_false,if_true,Nat.add_one_sub_one] <;> omega
    · refine ⟨⟨j,by omega⟩,fun s hs => ?_⟩
      dsimp only [Q]
      rw [inside n j (by omega),inside n (j+1) (by omega),hs]
      cases s ⟨j+1,by omega⟩ <;> simp only [combine,Nat.dist,Bool.false_eq_true,if_false,if_true,Nat.add_one_sub_one] <;> omega)
  have second := one_head μ p hp hp' C hm hi h (n+1) Q R (by
    intro l hl
    refine ⟨⟨j+1,by omega⟩,fun s hs => ?_⟩
    dsimp only [R]
    rw [inside (n+1) (j+1) (by omega),hs]
    simpa [combine,Q] using hl)
  exact (show p^2*(∫ ω, mark (P (row (fun i => C i ω) n)) ∂μ) = p*(p*_) by ring).le.trans
    ((mul_le_mul_of_nonneg_left first hp).trans second)

end PascalTails
end

section
open Finset Filter MeasureTheory ProbabilityTheory PascalCover PascalDensity PascalParityWindow PascalResidues PascalTails OMA.S_mo_479618
open scoped Topology
namespace PascalTailDensity

theorem shifted (f : ℕ → ℝ) (non : ∀ i, 0 ≤ f i) (a n m : ℕ) (h : a+n ≤ m) :
    ∑ i ∈ range n,f (a+i) ≤ ∑ i ∈ range m,f i := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => non i))
  rw [sum_range_add]
  linarith [sum_nonneg (s:=range a) (fun i _ => non i)]

theorem shift_block (x y : ℕ → ℕ → ℝ) (c : ℝ) (v k N : ℕ) (hv : k ≤ v)
    (yn : ∀ n j, 0 ≤ y n j)
    (le : ∀ n j, j ≤ n → c*x n j ≤ y (n+v) (j+k)) :
    c*block x 0 0 N ≤ block y 0 0 (N+v) := by
  unfold block
  simp only [Nat.zero_add,mul_sum]
  calc
    _ ≤ ∑ n ∈ range N, ∑ j ∈ range ((v+n)+1),y (v+n) j := by
      apply sum_le_sum
      intro n _
      apply le_trans _ (shifted (y (v+n)) (yn _) k (n+1) _ (by omega))
      apply sum_le_sum
      intro j hj
      simpa only [Nat.add_comm v n,Nat.add_comm k j] using le n j (by have := mem_range.mp hj; omega)
    _ ≤ _ := shifted (fun n => ∑ j ∈ range (n+1),y n j) (fun _ => sum_nonneg fun j _ => yn _ j) v N _ (by omega)

section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)

noncomputable def frequency (g : ℕ → ℝ) (N : ℕ) :=
  block (fun n j => ∫ ω, g (entry (fun i => C i ω) n j) ∂μ) 0 0 N / area N

include hp hp' hm hi h in
theorem tail (k : ℕ) : ∀ᶠ N : ℕ in atTop, (p^2)^k/16 ≤
    frequency μ C (fun a => mark (2^(k+1) ≤ a)) N := by
  let T (d n j : ℕ) := ∫ ω, mark (2^(d+1) ≤ entry (fun i => C i ω) n j) ∂μ
  let D (n j : ℕ) := ∫ ω, indicator 2 (entry (fun i => C i ω) n j) ∂μ
  have non (d n j : ℕ) : 0 ≤ T d n j := integral_nonneg (fun _ => by unfold mark; split <;> norm_num)
  have push (k n j : ℕ) (hj : 0 < j ∧ j < n) : (p^2)^k*D n j ≤ T k (n+2*k) (j+k) := by
    induction k with
    | zero =>
      simp only [pow_zero,one_mul,mul_zero,Nat.add_zero]
      dsimp [T,D]
      unfold entry
      apply integral_mono (integrable_row μ C hm n (fun l => indicator 2 (l.getD j 0)))
        (integrable_row μ C hm n (fun l => mark (2 ≤ l.getD j 0)))
      intro ω
      dsimp only [mark,indicator]
      split_ifs <;> first | (exfalso; omega) | norm_num
    | succ k ih =>
      have e := diamond μ p hp.le hp'.le C hm hi h (n+2*k) (j+k) (2^(k+1)) (by omega) (by omega)
      rw [pow_succ',mul_assoc]
      apply (mul_le_mul_of_nonneg_left ih (sq_nonneg p)).trans
      change p^2 * T k (n+2*k) (j+k) ≤ T (k+1) (n+2*(k+1)) (j+(k+1))
      rw [show n+2*(k+1)=n+2*k+2 by omega,show j+(k+1)=j+k+1 by omega]
      dsimp only [T]
      rw [pow_succ' 2 (k+1)]
      exact e
  have allsites (n j : ℕ) (hj : j ≤ n) : (p^2)^k*D n j ≤ T k (n+2*k) (j+k) := by
    by_cases h0 : j=0
    · subst j
      have eq : D n 0=0 := by simp only [D,entry,left_edge,indicator]; norm_num
      rw [eq,mul_zero]; apply non
    · by_cases he : j=n
      · subst j
        have eq : D n n=0 := by simp only [D,entry,right_edge,indicator]; norm_num
        rw [eq,mul_zero]; apply non
      · exact push k n j (by omega)
  have dens := residue_density μ p hp hp' C hm hi h 2 (Or.inr rfl)
  have ev : ∀ᶠ N : ℕ in atTop, 1/4 < block D 0 0 N / area N := dens (Ioi_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2))
  obtain ⟨K,hK⟩ := eventually_atTop.mp ev
  apply eventually_atTop.mpr
  refine ⟨max (max K 1) (2*k)+2*k,?_⟩
  intro N big
  let m := N-2*k
  have id : m+2*k=N := by dsimp [m]; omega
  have mk : K ≤ m := by dsimp [m]; omega
  have large : 2*k ≤ m := by dsimp [m]; omega
  have mn : 0 < m := by dsimp [m]; omega
  have pos : 0 < area m := by unfold area; positivity
  have posN : 0 < area N := by have : 0 < N := by omega
                               unfold area; positivity
  have lead := (lt_div_iff₀ pos).mp (hK m mk)
  have coeff := pow_nonneg (sq_nonneg p) k
  have top := shift_block D (T k) ((p^2)^k) (2*k) k m (by omega) (non k) allsites
  rw [id] at top
  have small : (N:ℝ) ≤ 2*m := by exact_mod_cast (by omega : N ≤ 2*m)
  have ar : area N ≤ 4*area m := by
    unfold area
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg (α:=ℝ) N) small]
  change (p^2)^k/16 ≤ block (T k) 0 0 N / area N
  rw [le_div_iff₀ posN]
  nlinarith only [top,mul_le_mul_of_nonneg_left lead.le coeff,mul_le_mul_of_nonneg_left ar coeff]

end
end PascalTailDensity
end

section
open Finset Filter MeasureTheory ProbabilityTheory PascalCover PascalDensity PascalParityWindow PascalResidues PascalTails PascalTailDensity OMA.S_mo_479618
namespace PascalMoments

theorem powers (s : ℕ) (hs : 0 < s) (K n : ℕ) :
    ∑ k ∈ range K, ((2:ℝ)^s)^k*mark (2^(k+1) ≤ n) ≤ (n:ℝ)^s := by
  have base : (2:ℝ) ≤ 2^s := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
  have geom (k : ℕ) : ∑ i ∈ range k, ((2:ℝ)^s)^i ≤ (2^s)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ (2^s)]
      nlinarith [mul_nonneg (sub_nonneg.mpr base) (show (0:ℝ) ≤ (2^s)^k by positivity)]
  induction K with
  | zero => simp
  | succ K ih =>
    by_cases tall : 2^(K+1) ≤ n
    · calc
        _ ≤ ∑ k ∈ range (K+1), ((2:ℝ)^s)^k := by
          apply sum_le_sum; intro k _
          unfold mark; split <;> simp <;> positivity
        _ ≤ _ := (geom _).trans (by
          rw [←pow_mul,Nat.mul_comm,pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast tall) s)
    · simpa only [sum_range_succ,mark,if_neg tall,mul_zero,add_zero] using ih

theorem divergence {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (s : ℕ) (hs : 0 < s) (large : 1 ≤ (2:ℝ)^s*p^2) :
    Tendsto (frequency μ C (fun a => (a:ℝ)^s)) atTop atTop := by
  let X (n j : ℕ) (ω : Ω) := entry (fun i => C i ω) n j
  have int (n j : ℕ) (f : ℕ → ℝ) : Integrable (fun ω => f (X n j ω)) μ :=
    integrable_row μ C hm n (fun l => f (l.getD j 0))
  have plus (a b : ℕ → ℝ) (N : ℕ) : frequency μ C (fun v => a v+b v) N =
      frequency μ C a N + frequency μ C b N := by
    unfold frequency block
    simp only [Nat.zero_add,← add_div]
    have add (n j : ℕ) : (∫ ω, a (entry (fun i => C i ω) n j)+b (entry (fun i => C i ω) n j) ∂μ) =
        (∫ ω, a (entry (fun i => C i ω) n j) ∂μ)+(∫ ω, b (entry (fun i => C i ω) n j) ∂μ) := integral_add (int n j a) (int n j b)
    simp_rw [add]
    simp only [sum_add_distrib]
  have scale (c : ℝ) (f : ℕ → ℝ) (N : ℕ) : frequency μ C (fun v => c*f v) N = c*frequency μ C f N := by
    unfold frequency block
    simp only [integral_const_mul,←mul_sum,mul_div_assoc]
  let g (k a : ℕ) := ((2:ℝ)^s)^k*mark (2^(k+1) ≤ a)
  have sum_freq (K N : ℕ) : frequency μ C (fun a => ∑ k ∈ range K,g k a) N =
      ∑ k ∈ range K, ((2:ℝ)^s)^k*frequency μ C (fun a => mark (2^(k+1) ≤ a)) N := by
    induction K with
    | zero => simp [frequency,block]
    | succ K ih =>
      simp only [sum_range_succ]
      rw [plus,ih,scale]
  have upper (K N : ℕ) : (∑ k ∈ range K, ((2:ℝ)^s)^k*frequency μ C (fun a => mark (2^(k+1) ≤ a)) N) ≤
      frequency μ C (fun a => (a:ℝ)^s) N := by
    rw [←sum_freq]
    apply div_le_div_of_nonneg_right _ (area_nonneg N)
    apply sum_le_sum; intro n _
    apply sum_le_sum; intro j _
    simp only [Nat.zero_add]
    exact integral_mono (int n j (fun a => ∑ k ∈ range K, g k a)) (int n j (fun a => (a:ℝ)^s)) (fun ω => powers s hs K _)
  apply tendsto_atTop.2
  intro M
  obtain ⟨K,hK⟩ := exists_nat_gt (16*M)
  have tails (k : ℕ) : ∀ᶠ N : ℕ in atTop, (1:ℝ)/16 ≤ ((2:ℝ)^s)^k *
      frequency μ C (fun a => mark (2^(k+1) ≤ a)) N := by
    filter_upwards [tail μ p hp hp' C hm hi h k] with N hn
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (by positivity))
    rw [←mul_div_assoc,←mul_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ large) (by norm_num)
  have both := (eventually_all_finset (range K)).mpr (fun k _ => tails k)
  filter_upwards [both] with N all
  have tot := sum_le_sum (s:=range K) (fun k hk => all k hk)
  simp only [sum_const,card_range,nsmul_eq_mul] at tot
  exact (show M ≤ (K:ℝ)*(1/16) by linarith).trans (tot.trans (upper K N))

end PascalMoments
end

section
open Finset PascalTails PascalCoinSpectrum PascalMass PascalDrift OMA.S_mo_479618
namespace PascalClip

noncomputable def clip (T : ℕ) (l : List ℕ) : ℝ := ∑ i ∈ range l.length, (min (l.getD i 0) T : ℕ)

noncomputable def evol (p : ℝ) (n : ℕ) (l : List ℕ) (f : List ℕ → ℝ) :=
  ∑ s : Fin (n+2) → Bool, (∏ i, law p (s i))*f (advance n l s)

theorem transfer_clip (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n T : ℕ) (hT : 1 ≤ T) (l : List ℕ) (len : l.length=n+1) (le : l.getD 0 0=1) (re : l.getD n 0=1) :
    2*p*clip T l ≤ evol p n l (clip (2*T)) := by
  let W (s : Fin (n+2) → Bool) := ∏ i, law p (s i)
  let A (j : ℕ) : ℝ := ((min (l.getD j 0) T : ℕ):ℝ)
  let B (j : ℕ) (s : Fin (n+2) → Bool) : ℝ := ((min ((advance n l s).getD j 0) (2*T) : ℕ):ℝ)
  let E (j : ℕ) := ∑ s, W s*B j s
  have wn (s : Fin (n+2) → Bool) : 0 ≤ W s := prod_nonneg (fun i _ => by cases e : s i <;> simp [law] <;> linarith)
  have entry (s : Fin (n+2) → Bool) (j : ℕ) (hj : j < n+2) :
      (advance n l s).getD j 0 = if j=0 ∨ j=n+1 then 1 else combine (s ⟨j,hj⟩) (l.getD (j-1) 0) (l.getD j 0) := by
    rw [List.getD_eq_getElem _ _ (by simp only [advance,List.length_ofFn]; omega)]
    simp only [advance,List.getElem_ofFn]
  have e0 (j : ℕ) (endp : j=0 ∨ j=n+1) : E j=1 := by
    have h (s : Fin (n+2) → Bool) : B j s=1 := by
      dsimp only [B]
      rw [entry s j (by omega),if_pos endp,min_eq_left (by omega),Nat.cast_one]
    simp only [E,h,mul_one]
    exact norm_weights p
  have one (j : ℕ) (hj : j < n) : p*(A j+A (j+1)) ≤ E (j+1) := by
    let i : Fin (n+2) := ⟨j+1,by omega⟩
    have bound (s : Fin (n+2) → Bool) : mark (s i=true)*(A j+A (j+1)) ≤ B (j+1) s := by
      dsimp only [B]
      rw [entry _ _ (by omega),if_neg (by omega)]
      by_cases h : s i=true
      · simp only [mark,if_pos h,one_mul,A,i] at *
        rw [h]
        simp only [combine,if_true,Nat.add_one_sub_one]
        exact_mod_cast (by omega : min (l.getD j 0) T+min (l.getD (j+1) 0) T ≤ min (l.getD j 0+l.getD (j+1) 0) (2*T))
      · simp only [mark,if_neg h,zero_mul]; positivity
    rw [← selected_weight p i,sum_mul]
    exact sum_le_sum (fun s _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bound s) (wn s))
  have local_sum := sum_le_sum (s:=range n) (fun j hj => one j (mem_range.mp hj))
  rw [←mul_sum,pair_sum,interior_sum,e0 0 (Or.inl rfl),e0 (n+1) (Or.inr rfl)] at local_sum
  have ends : A 0=1 ∧ A n=1 := by simp only [A,le,re,min_eq_left hT,Nat.cast_one,and_self]
  rw [ends.1,ends.2] at local_sum
  have total : evol p n l (clip (2*T)) = ∑ j ∈ range (n+2),E j := by
    unfold evol clip
    simp only [show ∀ s, (advance n l s).length=n+2 by intro s; simp [advance],mul_sum]
    exact sum_comm
  rw [total]
  change 2*p*(∑ j ∈ range l.length,A j) ≤ _
  rw [len]
  linarith

noncomputable def potential (p : ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 0
  | m+1, l => clip (2^(m+2)) l + (2*p)*potential p m l

theorem telescoped (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n m : ℕ) (l : List ℕ)
    (len : l.length=n+1) (le : l.getD 0 0=1) (re : l.getD n 0=1) :
    (2*p)^m*clip 2 l - clip (2^(m+1)) l ≤ evol p n l (potential p m)-potential p m l := by
  induction m with
  | zero => simp [potential,evol]
  | succ k ih =>
    have tr := transfer_clip p hp hp' n (2^(k+1)) (Nat.one_le_pow _ _ (by decide)) l len le re
    rw [← pow_succ' 2 (k+1)] at tr
    have eq : evol p n l (potential p (k+1)) = evol p n l (clip (2^(k+2))) + (2*p)*evol p n l (potential p k) := by
      unfold evol
      simp only [potential,mul_add,sum_add_distrib]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl; intro; intro; ring
    rw [eq,potential,pow_succ (2*p)]
    nlinarith only [tr,mul_le_mul_of_nonneg_left ih (show 0 ≤ 2*p by positivity)]

end PascalClip
end

section
open Filter Finset PascalDrift PascalClip
namespace PascalClipCertificate

noncomputable def budget (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => 2^(m+2)+(2*p)*budget p m

theorem bounded (p : ℝ) (hp : 0 ≤ p) (m : ℕ) (l : List ℕ) :
    0 ≤ potential p m l ∧ potential p m l ≤ budget p m*l.length := by
  induction m with
  | zero => simp [potential,budget]
  | succ m ih =>
    have h (T : ℕ) : 0 ≤ clip T l ∧ clip T l ≤ (T:ℝ)*l.length := by
      unfold clip
      constructor
      · positivity
      · calc
          _ ≤ ∑ _i ∈ range l.length,(T:ℝ) := by
            apply sum_le_sum; intro i _
            exact_mod_cast min_le_right (l.getD i 0) T
          _ = _ := by simp [mul_comm]
    rw [potential,budget]
    have f := h (2^(m+2))
    push_cast at f
    constructor
    · exact add_nonneg f.1 (mul_nonneg (by positivity) ih.1)
    · nlinarith only [f.2,mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 2*p by positivity)]

theorem clip_mass (T : ℕ) (l : List ℕ) : clip T l ≤ (l.sum:ℝ) := by
  unfold clip
  have copy : List.ofFn (fun j : Fin l.length => l.getD j 0) = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getD_eq_getElem _ _ hj]
  have h := congrArg List.sum copy
  rw [Fin.sum_ofFn,Fin.sum_univ_eq_sum_range (fun j => l.getD j 0) l.length] at h
  rw [←h,Nat.cast_sum]
  apply sum_le_sum; intro i _
  exact_mod_cast min_le_left (l.getD i 0) T

theorem clip_hits (n : ℕ) (l : List ℕ) (len : l.length=n+1) : 2*hits n l ≤ clip 2 l := by
  unfold clip hits
  rw [len,mul_sum]
  apply sum_le_sum; intro j _
  split_ifs with yes
  · rw [mul_one,min_eq_right (by omega)]
    norm_num
  · rw [mul_zero]; positivity

theorem certificate (p : ℝ) (hp : 1/2 < p) (hp' : p ≤ 1) (L : ℝ) :
  ∃ B : ℝ, 0 ≤ B ∧ ∃ V : List ℕ → ℝ,
    (∀ l, |V l| ≤ B*l.length) ∧
    ∀ (n : ℕ) (l : List ℕ), l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
      L*hits n l ≤ (l.sum:ℝ) + evol p n l V - V l + B := by
  have p0 : 0 ≤ p := by linarith
  have growth := tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 2*p)
  obtain ⟨m,hm⟩ := (growth.eventually_ge_atTop (L/2)).exists
  have bn : 0 ≤ budget p m := by
    have a := bounded p p0 m [1]
    simpa using a.1.trans a.2
  refine ⟨budget p m,bn,potential p m,fun l => ?_,?_⟩
  · exact (abs_of_nonneg (bounded p p0 m l).1).le.trans (bounded p p0 m l).2
  intro n l len le re
  have hs : 0 ≤ hits n l := sum_nonneg (fun i _ => by split <;> norm_num)
  have (u : ℝ) : L/2 ≤ u → L ≤ 2*u := by intro h; linarith
  have a := mul_le_mul_of_nonneg_right (this _ hm) hs
  have b := mul_le_mul_of_nonneg_left (clip_hits n l len) (show 0 ≤ (2*p)^m by positivity)
  have c := telescoped p p0 hp' n m l len le re
  nlinarith only [a,b,c,bn,clip_mass (2^(m+1)) l]

end PascalClipCertificate
end

#print axioms PascalResidues.residue_density
#print axioms PascalSmallBias.lower_mean
#print axioms PascalMoments.divergence
#print axioms PascalClipCertificate.certificate
