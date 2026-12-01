import OMAReductions.R_mo_479618_R2
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The second binary digit of the randomized Pascal triangle

Independent signs are seeded below runs of odd parents. They propagate with
binomial multiplicities inside even triangles. Lucas's theorem controls their
mixing rate, and a recursive partition covers every prefix. For each 0<p<1
the expected frequencies of both even residue classes modulo four tend to 1/2.

Source https://mathoverflow.net/questions/479618
Credit @Oceanswave
-/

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

open Finset Filter MeasureTheory PascalCover PascalDensity PascalResidues PascalParityWindow OMA.S_mo_479618
open scoped Topology

theorem OMA.solution : OMA.R_mo_479618_R2.H1 := by
  intro Ω _ μ _ p C hp hp' hm hi h
  have hd := residue_density μ p hp hp' C hm hi h 2 (Or.inr rfl)
  unfold block area at hd
  simp only [Nat.zero_add] at hd
  change Tendsto (fun N : ℕ => (∑ n ∈ range N, ∫ ω, ∑ j ∈ range (n+1),
    indicator 2 (entry (fun i => C i ω) n j) ∂μ) / ((N:ℝ)*(N+1)/2)) atTop (𝓝 (1/2))
  have inte (n j : ℕ) : Integrable (fun ω => indicator 2 (entry (fun i => C i ω) n j)) μ :=
    integrable_row μ C hm n (fun l => indicator 2 (l.getD j 0))
  simpa only [integral_finsetSum _ (fun j _ => inte _ j)] using hd
