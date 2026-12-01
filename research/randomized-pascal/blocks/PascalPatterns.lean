import PascalPartial
import Mathlib.Algebra.BigOperators.ModEq
open Finset PascalBinary
namespace PascalBlock

/-- The exponent of seed i in the product of the flags at offsets in S. -/
def exponent (S : Finset ℕ) (r i : ℕ) := ∑ j ∈ S, if j ≤ i then r.choose (i-j) else 0

theorem pivot {S : Finset ℕ} (ne : S.Nonempty) (w s b a t : ℕ)
    (width : ∀ j ∈ S, j ≤ w) (room : a+w < 2^s) :
    exponent S (b*2^s+a) (t*2^s+S.min' ne) ≡ b.choose t [MOD 2] := by
  let m := S.min' ne
  let D := 2^s
  have dm : 0 < D := by dsimp [D]; positivity
  have ha : a < 2^s := by omega
  have lead : m ∈ S := S.min'_mem ne
  have term (j : ℕ) (hj : j ∈ S) (neq : j ≠ m) :
      (if j ≤ t*D+m then (b*D+a).choose (t*D+m-j) else 0) ≡ 0 [MOD 2] := by
    have down : m < j := lt_of_le_of_ne (S.min'_le j hj) (Ne.symm neq)
    have upper := width j hj
    split_ifs with h
    · cases t with
      | zero => simp at h; omega
      | succ u =>
        have shape : (u+1)*D+m-j = u*D+(D-(j-m)) := by rw [Nat.succ_mul]; dsimp [D] at *; omega
        have lo : D-(j-m)<2^s := by dsimp [D]; omega
        have above : a < D-(j-m) := by dsimp [D]; omega
        rw [shape]
        have hsplit := split_digits s b u a (D-(j-m)) ha lo
        simpa [Nat.choose_eq_zero_of_lt above,D] using hsplit
    · rfl
  unfold exponent
  refine (Nat.sum_modEq_single (a := m) (fun absent => (absent lead).elim) term).trans ?_
  simp only [Nat.le_add_left,if_true,Nat.add_sub_cancel]
  simpa [D,m] using split_digits s b t a 0 ha (by positivity)

theorem many_pivots {S : Finset ℕ} (ne : S.Nonempty) (w s b a : ℕ)
    (width : ∀ j ∈ S, j ≤ w) (room : a+w < 2^s) :
    weight b ≤ ((univ : Finset (Fin (b*2^s+a+w+1))).filter
      (fun i : Fin _ => Odd (exponent S (b*2^s+a) i.val))).card := by
  rw [← PascalDensity.count_weight]
  unfold PascalWindowBias.count
  let D := 2^s
  have dm : 0<D := by dsimp [D]; positivity
  let embed (t : Fin (b+1)) : Fin (b*2^s+a+w+1) :=
    ⟨t.val*D+S.min' ne, by
      have ht := Nat.mul_le_mul_right D (show t.val ≤ b by omega)
      have hm := width _ (S.min'_mem ne)
      dsimp [D] at ht ⊢; omega⟩
  apply Finset.card_le_card_of_injOn embed
  · intro t ht
    simp only [Finset.mem_coe,mem_filter,mem_univ,true_and] at ht ⊢
    rw [Nat.odd_iff] at ht ⊢
    exact Eq.trans (pivot ne w s b a t width room) ht
  · intro t _ u _ eq
    have e := congrArg Fin.val eq
    change t.val*D+_ = u.val*D+_ at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right dm (Nat.add_right_cancel e))
end PascalBlock
open Finset PascalBinary
namespace PascalBlock

def exponentCount (S : Finset ℕ) (w r : ℕ) : ℕ :=
  ((univ : Finset (Fin (r+w+1))).filter (fun i : Fin _ => Odd (exponent S r i.val))).card

private theorem grouped (f : ℕ → ℝ) (n d : ℕ) :
    ∑ i ∈ range (n*d), f i =
    ∑ b ∈ range n, ∑ a ∈ range d, f (b*d+a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

/-- All but w residue classes per dyadic block have disjoint leading pivots. -/
theorem sum_exponent {S : Finset ℕ} (ne : S.Nonempty) (w : ℕ) (width : ∀ j ∈ S, j ≤ w)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s k : ℕ) :
    ∑ r ∈ range (2^k), q^(exponentCount S w r) ≤
      (2:ℝ)^s*(1+q)^k + (w/(2:ℝ)^s)*2^k := by
  let D := 2^s
  have Dpos : 0 < D := by dsimp [D]; positivity
  have qone (r : ℕ) : q^(exponentCount S w r) ≤ 1 := pow_le_one₀ hq hq'
  have stripe (b : ℕ) :
      ∑ a ∈ range D, q^(exponentCount S w (b*D+a)) ≤ (D:ℝ)*q^weight b+w := by
    let good := D-w
    have len : D = good+(D-good) := by dsimp [good]; omega
    calc
      _ = (∑ a ∈ range good, q^(exponentCount S w (b*D+a))) +
          ∑ i ∈ range (D-good), q^(exponentCount S w (b*D+(good+i))) := by
        simpa only [← len] using sum_range_add (fun a => q^(exponentCount S w (b*D+a))) good (D-good)
      _ ≤ (good:ℝ)*q^weight b+(D-good:ℕ) := by
        apply add_le_add
        · calc
            _ ≤ ∑ _a ∈ range good, q^weight b := by
              apply sum_le_sum
              intro a ha
              have h := mem_range.mp ha
              exact pow_le_pow_of_le_one hq hq' (many_pivots ne w s b a width (by dsimp [D,good] at *; omega))
            _ = _ := by simp
        · simpa using sum_le_sum (s := range (D-good)) (fun i _ => qone (b*D+(good+i)))
      _ ≤ _ := by
        have hgood : good ≤ D := Nat.sub_le ..
        have rest : D-good ≤ w := by dsimp [good]; omega
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hgood) (pow_nonneg hq _)) (by exact_mod_cast rest)
  by_cases small : k < s
  · have bound := sum_le_sum (s := range (2^k)) (fun r _ => qone r)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat] at bound
    have ds : (2:ℝ)^k ≤ 2^s := pow_le_pow_right₀ (by norm_num) small.le
    have gain : (1:ℝ) ≤ (1+q)^k := one_le_pow₀ (by linarith)
    have add : 0 ≤ w/(2:ℝ)^s*2^k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left gain (by positivity : 0 ≤ (2:ℝ)^s)]
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    rw [pow_add, Nat.mul_comm (2^s) (2^l), grouped]
    have sum := sum_le_sum (s := range (2^l)) (fun b _ => stripe b)
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at sum
    have bound := sum_mixing q hq hq' l
    have gain : (1+q)^l ≤ (1+q)^(s+l) := pow_le_pow_right₀ (by linarith) (by omega)
    have step := mul_le_mul_of_nonneg_left (bound.trans gain) (show 0 ≤ (D:ℝ) by positivity)
    have cast : (D:ℝ)=(2:ℝ)^s := by simp [D]
    rw [cast] at step
    simp only [Nat.cast_pow,Nat.cast_ofNat] at sum
    have cancel : w/(2:ℝ)^s * 2^(s+l) = 2^l*w := by rw [pow_add]; field_simp
    rw [cancel]
    exact sum.trans (add_le_add_left step _)
end PascalBlock

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_479618
open PascalFiniteLaw (row_agrees finite_coin_formula)
open PascalParityWindow PascalCoinSpectrum
namespace PascalBlock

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


def character (S : Finset ℕ) (c : ℕ × ℕ → Bool) (n j : ℕ) :=
  ∏ a ∈ S, flag (entry c n (j+a))

theorem abs_character (S : Finset ℕ) (c : ℕ × ℕ → Bool) (n j : ℕ) :
    |character S c n j| = 1 := by simp [character,Finset.abs_prod,abs_flag]

private theorem pad (f : ℕ → ℝ) {d w : ℕ} (le : d ≤ w) (r : ℕ) :
    (∏ i : Fin (r+1), (f (d+i.val))^(r.choose i)) =
    ∏ i : Fin (r+w+1), (f i.val)^(if d ≤ i.val then r.choose (i.val-d) else 0) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (f (d+i))^(r.choose i)),
    Fin.prod_univ_eq_prod_range (fun i => (f i)^(if d ≤ i then r.choose (i-d) else 0))]
  have len : r+w+1=d+(r+1)+(w-d) := by omega
  rw [len,prod_range_add _ (d+(r+1)) (w-d),prod_range_add _ d (r+1)]
  have initial : (∏ i ∈ range d, f i^(if d ≤ i then r.choose (i-d) else 0))=1 :=
    prod_eq_one (fun i hi => by rw [if_neg (Nat.not_le_of_lt (mem_range.mp hi)),pow_zero])
  rw [initial,one_mul]
  have last : (∏ i ∈ range (w-d), f (d+(r+1)+i)^
      (if d ≤ d+(r+1)+i then r.choose (d+(r+1)+i-d) else 0))=1 := by
    apply prod_eq_one
    intro i _
    rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega),pow_zero]
  rw [last,mul_one]
  simp

theorem character_factor (S : Finset ℕ) (w : ℕ) (width : ∀ d ∈ S, d ≤ w)
    (c : ℕ × ℕ → Bool) (m b r : ℕ) (hw : b+r+w+1 ≤ m)
    (odd : ∀ k ≤ r+w+1, m.choose (b+k)%2=1) :
    character S c (m+1+r) (b+r+1) =
      ∏ i : Fin (r+w+1),
      (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
        flip (c (m+1,b+i+1))) ^ exponent S r i := by
  let f (i : ℕ) := flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) * flip (c (m+1,b+i+1))
  unfold character
  calc
    _ = ∏ d ∈ S, ∏ i : Fin (r+w+1), (f i)^(if d ≤ i.val then r.choose (i.val-d) else 0) := by
      apply prod_congr rfl
      intro d hd
      have bound := width d hd
      rw [← pad f bound]
      have h := entry_factor c m (b+d) r (by omega) (fun k hk => by
        rw [Nat.add_assoc]; exact odd _ (by omega))
      simpa only [f,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    _ = _ := by
      rw [Finset.prod_comm]
      apply prod_congr rfl
      intro i _
      simp only [f,exponent,Finset.prod_pow_eq_pow_sum]

theorem character_bias (S : Finset ℕ) (w : ℕ) (width : ∀ d ∈ S, d ≤ w) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0  ≤  p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (m b r : ℕ) (hw : b+r+w+1 ≤ m) (odd : ∀ k  ≤  r+w+1, m.choose (b+k)%2=1) :
    |∫ ω, character S (fun i => C i ω) (m+1+r) (b+r+1) ∂μ|  ≤  |1-2*p|^((univ : Finset (Fin (r+w+1))).filter (fun i : Fin _ => Odd (exponent S r i.val))).card := by
  classical
  let J := Fin (m+1) × Fin (m+1)
  let K := Fin (r+w+1)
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
  let f (a : J → Bool) (v : K → Bool) := ∏ i, (offset a i*flip (v i))^(exponent S r i)
  have rep (ω : Ω) : character S (fun i => C i ω) (m+1+r) (b+r+1) =
      f (fun j => C (idx (.inl j)) ω) (fun k => C (idx (.inr k)) ω) := by
    rw [character_factor S w width _ _ _ _ hw odd]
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
    simp [law]
  calc
    _  ≤  ∑ a : J → Bool, |wt a * ∑ v : K → Bool, (∏ i,law p (v i))*f a v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : J → Bool, wt a * |1-2*p| ^ ((univ : Finset K).filter (fun i : K => Odd (exponent S r i.val))).card := by
      apply sum_congr rfl
      intro a _
      rw [abs_mul,abs_of_nonneg (non a)]
      exact congrArg (wt a * ·) (abs_coin_product p (offset a) (fun _ => abs_flag _) (fun i : K => exponent S r i))
    _ = _ := by rw [← sum_mul,total,one_mul]

end PascalBlock
open Finset PascalBinary PascalCover
namespace PascalBlock

theorem hole_cost (x : ℕ → ℕ → ℝ) (S : Finset ℕ) (w : ℕ) (q : ℝ)
    (unit : ∀ n j, x n j ≤ 1)
    (window : ∀ m b r, b+r+w+1 ≤ m → (∀ i ≤ r+w+1, m.choose (b+i)%2=1) →
      x (m+1+r) (b+r+1) ≤ q^exponentCount S w r)
    (hq : 0 ≤ q) (k R J : ℕ) (valid : J ≤ R) (pat : pattern R J (2^(k+1))) :
    hole x R J (2^k) ≤ (2:ℝ)^k*((∑ t ∈ range (2^k), q^exponentCount S w t)+w) := by
  let d := 2^k
  have hd : 0 < d := by dsimp [d]; positivity
  have base (i : ℕ) (hi : i < d) : (R+(d-1)).choose (J+i)%2 = 1 :=
    (pat (d-1) (by rw [pow_succ']; change d-1 < 2*d; omega) i (by omega)).trans (all_odd k i hi)
  have line (t : ℕ) (ht : t < d) :
      ∑ i ∈ range (d-(t+1)), x (R+d+t) (J+t+1+i) ≤ (d:ℝ)*q^exponentCount S w t+w := by
    let good := d-(t+w+1)
    let rest := d-(t+1)-good
    have len : good+rest=d-(t+1) := by dsimp [good,rest]; omega
    have bound (i : ℕ) (hi : i < good) : x (R+d+t) (J+t+1+i) ≤ q^exponentCount S w t := by
      have hs : i+t+w+1 < d := by dsimp [good] at hi; omega
      have a := window (R+(d-1)) (J+i) t (by omega) (fun j hj => by
        rw [Nat.add_assoc]; exact base _ (by omega))
      rwa [show R+(d-1)+1+t=R+d+t by omega,show J+i+t+1=J+t+1+i by omega] at a
    let f := fun i => x (R+d+t) (J+t+1+i)
    change ∑ i ∈ range (d-(t+1)), f i ≤ _
    rw [← len,sum_range_add]
    have first := sum_le_sum (s := range good) (fun i hi => bound i (mem_range.mp hi))
    have second := sum_le_sum (s := range rest) (fun i _ => unit (R+d+t) (J+t+1+(good+i)))
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at first second
    have g : good ≤ d := Nat.sub_le ..
    have u : rest ≤ w := by dsimp [good,rest]; omega
    exact add_le_add (first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast g) (pow_nonneg hq _)))
      (second.trans (by exact_mod_cast u))
  have result := sum_le_sum (s := range d) (fun t ht => line t (mem_range.mp ht))
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←mul_add] at result
  simpa only [hole,d,Nat.cast_pow,Nat.cast_ofNat] using result

theorem dyadic_cost (x : ℕ → ℕ → ℝ) {S : Finset ℕ} (ne : S.Nonempty)
    (w : ℕ) (width : ∀ j ∈ S, j ≤ w) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (unit : ∀ n j, x n j ≤ 1)
    (window : ∀ m b r, b+r+w+1 ≤ m → (∀ i ≤ r+w+1, m.choose (b+i)%2=1) →
      x (m+1+r) (b+r+1) ≤ q^exponentCount S w r)
    (s k R J : ℕ) (valid : J ≤ R) (pat : pattern R J (2^k)) :
    block x R J (2^k) ≤ ((2:ℝ)^s+w+1)*(k+1)*(max 3 (2*(1+q)))^k +
      (w/(2:ℝ)^s)*4^k := by
  let C := (2:ℝ)^s+w+1
  let z := max 3 (2*(1+q))
  let δ := w/(2:ℝ)^s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hz : 3 ≤ z := le_max_left ..
  have hz0 : 0 ≤ z := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  change _ ≤ C*(k+1)*z^k+δ*4^k
  induction k generalizing R J with
  | zero =>
    have h := unit R J
    simp only [pow_zero,block,sum_range_one,Nat.add_zero,Nat.cast_zero,zero_add,mul_one]
    dsimp [C]; linarith [show (0:ℝ) ≤ 2^s by positivity,show (0:ℝ) ≤ w by positivity]
  | succ k ih =>
    let d := 2^k
    have hd : 0 < d := by dsimp [d]; positivity
    have dim : 2^(k+1)=2*d := pow_succ' ..
    have hhole := hole_cost x S w q unit window hq k R J valid pat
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
    have a := ih R J valid left
    have b := ih (R+d) J (by omega) low0
    have c := ih (R+d) (J+d) (by omega) low1
    have bound := sum_exponent ne w width q hq hq' s k
    have twok : (2:ℝ)^k ≤ z^k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    have mix : (2:ℝ)^k*(1+q)^k ≤ z^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (le_max_right ..) _
    have four : (2:ℝ)^k*2^k=4^k := by rw [← mul_pow]; norm_num
    have hole : hole x R J d ≤ C*z^k+δ*4^k := by
      calc
        _ ≤ (2:ℝ)^k*((∑ t ∈ range d, q^exponentCount S w t)+w) := hhole
        _ ≤ 2^k*((2:ℝ)^s*(1+q)^k+δ*2^k+w) :=
          mul_le_mul_of_nonneg_left (add_le_add_left bound _) (by positivity)
        _ = 2^s*((2:ℝ)^k*(1+q)^k)+w*2^k+δ*4^k := by rw [← four]; ring
        _ ≤ C*z^k+δ*4^k := by
          dsimp [C]
          nlinarith only [mul_le_mul_of_nonneg_left mix (by positivity : (0:ℝ) ≤ 2^s),
            mul_le_mul_of_nonneg_left twok (by positivity : (0:ℝ) ≤ w),pow_nonneg hz0 k]
    rw [partition]
    simp only [Nat.cast_succ,pow_succ]
    have step := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ C*((k:ℝ)+1+1)*z^k by positivity)
    dsimp only [d] at a b c hole ⊢
    linarith only [a,b,c,hole,step,mul_nonneg hC (pow_nonneg hz0 k)]
end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalCover PascalDensity PascalParityWindow
open scoped Topology
namespace PascalBlock

private theorem prefix_decay (A : ℕ → ℝ) (non : ∀ n, 0 ≤ A n) (mono : Monotone A)
    (w : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz' : z < 4)
    (bound : ∀ s k : ℕ, A (2^k) ≤ ((2:ℝ)^s+w+1)*(k+1)*z^k+(w/(2:ℝ)^s)*4^k) :
    Tendsto (fun n => A n / area n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (16*(w:ℝ)/e) (by norm_num : (1:ℝ)<2)
  let δ := w/(2:ℝ)^s
  let C := (2:ℝ)^s+w+1
  have cs : 0 ≤ C := by dsimp [C]; positivity
  have ds : 0 ≤ δ := by dsimp [δ]; positivity
  have slack : 8*δ < e/2 := by
    have h := (div_lt_iff₀ he).mp hs
    dsimp [δ]; rw [mul_div_assoc',div_lt_iff₀ (by positivity)]; linarith
  have q : 0 ≤ z/4 := by positivity
  have q' : z/4 < 1 := by linarith
  have decay : Tendsto (fun k : ℕ => (8*C)*((k+1:ℝ)*(z/4)^k)) atTop (𝓝 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one q q'
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one q q'
    simpa only [add_mul,one_mul,add_zero,mul_zero] using (a.add b).const_mul (8*C)
  rw [Metric.tendsto_atTop] at decay
  obtain ⟨K,hK⟩ := decay (e/2) (by positivity)
  refine ⟨2^K, fun N hN => ?_⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2^K) hN
  let k := Nat.log 2 N + 1
  have hk : K ≤ k := by have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN; dsimp [k]; omega
  have a : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have b : 2^k ≤ 2*N := by
    dsimp [k]; rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have b' : (2:ℝ)^k ≤ 2*(N:ℝ) := by exact_mod_cast b
  have four : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have den : (4:ℝ)^k ≤ 8*area N := by
    rw [four]; unfold area; nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (2:ℝ)^k) b']
  have apos : 0 < area N := by unfold area; positivity
  have small := hK k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (non N) apos.le)]
  have av : A N / area N ≤ 8*(C*(k+1)*(z/4)^k+δ) := by
    rw [div_le_iff₀ apos]
    calc
      A N ≤ C*(k+1)*z^k+δ*4^k := (mono a).trans (bound s k)
      _ = (C*(k+1)*(z/4)^k+δ)*4^k := by rw [div_pow]; field_simp
      _ ≤ (C*(k+1)*(z/4)^k+δ)*(8*area N) :=
        mul_le_mul_of_nonneg_left den (by positivity)
      _ = _ := by ring
  linarith

/-- Every nonempty finite Walsh character has vanishing absolute expectation
when averaged over the triangle, for every nondegenerate coin bias. -/
theorem character_decay {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (S : Finset ℕ) (ne : S.Nonempty) :
    Tendsto (fun N => block (fun n j => |∫ ω, character S (fun i => C i ω) n j ∂μ|) 0 0 N /
      area N) atTop (𝓝 0) := by
  let w := S.max' ne
  have width (i : ℕ) (mem : i ∈ S) : i ≤ w := S.le_max' i mem
  let q := |1-2*p|
  have hq : 0 ≤ q := abs_nonneg _
  have qlt : q < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  let x (n j : ℕ) := |∫ ω, character S (fun i => C i ω) n j ∂μ|
  have unit (n j : ℕ) : x n j ≤ 1 := by
    apply abs_integral_le_integral_abs.trans
    simp only [abs_character,integral_const,probReal_univ,smul_eq_mul,one_mul,le_refl]
  have non (n : ℕ) : 0 ≤ block x 0 0 n := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have mono : Monotone (block x 0 0) := fun _ _ hl =>
    sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  apply prefix_decay _ non mono w (max 3 (2*(1+q))) (by positivity) (max_lt (by norm_num) (by linarith))
  intro s k
  exact dyadic_cost x ne w width q hq qlt.le unit
    (fun m b r hw odd => character_bias S w width μ p hp.le hp'.le C hm hi h m b r hw odd)
    s k 0 0 (by decide) (by intro n hn j hj; simp)
end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalBinary PascalCover PascalDensity PascalParityWindow
open scoped Topology
namespace PascalBlock

def residue (v : Bool) : ℕ := if v then 2 else 0
noncomputable def wordIndicator (T : Finset ℕ) (v : ℕ → Bool) (a : ℕ → ℕ) : ℝ :=
  if ∀ d ∈ T, a d % 4 = residue (v d) then 1 else 0

theorem single_factor (v : Bool) (a : ℕ) (even : a%2=0) :
    1 + PascalCoinSpectrum.flip v * flag a =
    if a%4=residue v then 2 else 0 := by
  cases v <;> simp only [residue,PascalCoinSpectrum.flip,flag,Bool.false_eq_true,if_false,if_true]
  all_goals split_ifs <;> first | (exfalso; omega) | norm_num

theorem expansion (T : Finset ℕ) (v : ℕ → Bool) (a : ℕ → ℕ) (even : ∀ i ∈ T, a i%2=0) :
    2^T.card * wordIndicator T v a = ∑ S ∈ T.powerset,
      (∏ d ∈ S, PascalCoinSpectrum.flip (v d))*(∏ d ∈ S, flag (a d)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← prod_one_add]
  have factors : (∏ d ∈ T, (1+PascalCoinSpectrum.flip (v d)*flag (a d))) =
      ∏ d ∈ T, (if a d%4=residue (v d) then (2:ℝ) else 0) :=
    prod_congr rfl (fun d hd => single_factor _ _ (even d hd))
  rw [factors]
  by_cases yes : ∀ d ∈ T, a d%4=residue (v d)
  · unfold wordIndicator
    rw [if_pos yes,mul_one]
    calc
      _ = ∏ _d ∈ T, (2:ℝ) := by simp
      _ = _ := prod_congr rfl (fun d hd => (if_pos (yes d hd)).symm)
  · unfold wordIndicator; rw [if_neg yes,mul_zero]
    push Not at yes
    obtain ⟨d,hd,diff⟩ := yes
    exact (prod_eq_zero hd (if_neg diff)).symm

theorem parity_everywhere (c : ℕ × ℕ → Bool) (n j : ℕ) :
    entry c n j%2=n.choose j%2 := by
  by_cases le : j ≤ n
  · exact entry_parity c n j le
  · unfold entry
    rw [List.getD_eq_default _ _ (by rw [row_length]; omega),Nat.choose_eq_zero_of_lt (by omega : n < j)]

theorem shifted_odd (n d : ℕ) :
    ∑ j ∈ range (n+1), (digit n (j+d):ℝ) ≤ ∑ j ∈ range (n+1), (digit n j:ℝ) := by
  have tail : (∑ i ∈ range d, (digit n (n+1+i):ℝ))=0 := by
    apply sum_eq_zero
    intro i _
    simp [digit,Nat.choose_eq_zero_of_lt (by omega : n < n+1+i)]
  have eq := sum_range_add (fun j => (digit n j:ℝ)) d (n+1)
  rw [Nat.add_comm d (n+1),sum_range_add,tail,add_zero] at eq
  have non : 0 ≤ ∑ i ∈ range d, (digit n i:ℝ) := sum_nonneg (by intros; positivity)
  simpa only [Nat.add_comm d] using (show ∑ j ∈ range (n+1), (digit n (d+j):ℝ) ≤ _ from
    le_of_le_of_eq (le_add_of_nonneg_left non) eq.symm)

theorem block_sum (I : Finset α) (F : α → ℕ → ℕ → ℝ) (N : ℕ) :
    block (fun n j => ∑ i ∈ I, F i n j) 0 0 N = ∑ i ∈ I, block (F i) 0 0 N := by
  simp only [block,Nat.zero_add]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := range (n+1))]

theorem word_error {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (T : Finset ℕ) (v : ℕ → Bool) (n j : ℕ) :
    |(∫ ω, wordIndicator T v (fun d => entry (fun i => C i ω) n (j+d)) ∂μ) - 1/(2:ℝ)^T.card| ≤
      (∑ S ∈ T.powerset.erase ∅, |∫ ω, character S (fun i => C i ω) n j ∂μ|) +
      ∑ d ∈ T, (digit n (j+d):ℝ) := by
  classical
  let a (ω : Ω) (d : ℕ) := entry (fun i => C i ω) n (j+d)
  let X (ω : Ω) := wordIndicator T v (a ω)
  let c (S : Finset ℕ) := ∏ d ∈ S, PascalCoinSpectrum.flip (v d)
  let Y (S : Finset ℕ) (ω : Ω) := character S (fun i => C i ω) n j
  have yi (S : Finset ℕ) : Integrable (Y S) μ :=
    PascalResidues.integrable_row μ C hm n (fun l => ∏ d ∈ S, flag (l.getD (j+d) 0))
  have norm (S : Finset ℕ) : |c S|=1 := by
    dsimp [c]; rw [Finset.abs_prod]; apply prod_eq_one; intro d _; cases v d <;> norm_num [PascalCoinSpectrum.flip]
  have u : 1 ≤ (2:ℝ)^T.card := one_le_pow₀ (by norm_num)
  have pos : 0 < (2:ℝ)^T.card := by positivity
  by_cases even : ∀ d ∈ T, n.choose (j+d)%2=0
  · have point (ω : Ω) : 2^T.card*X ω = ∑ S ∈ T.powerset, c S * Y S ω :=
      expansion T v (a ω) (fun d hd => (parity_everywhere _ _ _).trans (even d hd))
    have ex : 2^T.card*(∫ ω, X ω ∂μ) = ∑ S ∈ T.powerset, c S * ∫ ω, Y S ω ∂μ := by
      rw [← integral_const_mul]
      simp_rw [point]
      rw [integral_finsetSum _ (fun S _ => (yi S).const_mul _)]
      simp_rw [integral_const_mul]
    have empty : (∅ : Finset ℕ) ∈ T.powerset := mem_powerset.mpr (empty_subset T)
    rw [← add_sum_erase _ _ empty] at ex
    have zero : c ∅*(∫ ω, Y ∅ ω ∂μ)=1 := by simp [c,Y,character]
    rw [zero] at ex
    have eq : 2^T.card*((∫ ω, X ω ∂μ)-1/2^T.card) =
        ∑ S ∈ T.powerset.erase ∅, c S * ∫ ω, Y S ω ∂μ := by
      rw [mul_sub,ex,mul_one_div_cancel (ne_of_gt pos)]; ring
    have absEq := congrArg abs eq
    rw [abs_mul,abs_of_pos pos] at absEq
    have upper := Finset.abs_sum_le_sum_abs (fun S => c S*(∫ ω,Y S ω ∂μ)) (T.powerset.erase ∅)
    simp only [abs_mul,norm,one_mul] at upper
    have small := (le_mul_of_one_le_left (abs_nonneg _) u).trans (absEq.le.trans upper)
    exact small.trans (le_add_of_nonneg_right (sum_nonneg (by intros; positivity)))
  · push Not at even
    obtain ⟨d,hd,odd⟩ := even
    have one : digit n (j+d)=1 := by rw [digit,if_pos (Nat.odd_iff.mpr (by omega))]
    have count := Finset.single_le_sum (fun i (_ : i ∈ T) => Nat.cast_nonneg (α := ℝ) (digit n (j+i))) hd
    rw [one,Nat.cast_one] at count
    have xi : Integrable X μ := PascalResidues.integrable_row μ C hm n (fun l => wordIndicator T v (fun d => l.getD (j+d) 0))
    have bounds (ω : Ω) : 0 ≤ X ω ∧ X ω ≤ 1 := by dsimp [X,wordIndicator]; split <;> norm_num
    have low : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg (fun ω => (bounds ω).1)
    have high : (∫ ω, X ω ∂μ) ≤ 1 := by simpa using integral_mono xi (integrable_const (1:ℝ)) (fun ω => (bounds ω).2)
    have inverse : 1/(2:ℝ)^T.card ≤ 1 := (div_le_one pos).mpr u
    have dev : |(∫ ω, X ω ∂μ)-1/(2:ℝ)^T.card| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [one_div_pos.mpr pos]⟩
    exact dev.trans (count.trans (le_add_of_nonneg_left (sum_nonneg (by intros; exact abs_nonneg _))))
end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalBinary PascalCover PascalDensity PascalParityWindow
open scoped Topology
namespace PascalBlock

noncomputable def wordProb {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℕ × ℕ → Ω → Bool) (T : Finset ℕ) (v : ℕ → Bool) (n j : ℕ) : ℝ :=
  ∫ ω, wordIndicator T v (fun d => entry (fun i => C i ω) n (j+d)) ∂μ

theorem block_mono {F G : ℕ → ℕ → ℝ} (le : ∀ n j, F n j ≤ G n j) (N : ℕ) :
    block F 0 0 N ≤ block G 0 0 N :=
  sum_le_sum (fun n _ => sum_le_sum (fun j _ => le (0+n) (0+j)))

theorem word_global {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (T : Finset ℕ) (v : ℕ → Bool) (N : ℕ) :
    block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 N ≤
      (∑ S ∈ T.powerset.erase ∅, block (fun n j => |∫ ω, character S (fun i => C i ω) n j ∂μ|) 0 0 N) +
      T.card * block (fun n j => (digit n j:ℝ)) 0 0 N := by
  have le := block_mono (word_error μ C hm T v) N
  have add (F G : ℕ → ℕ → ℝ) : block (fun n j => F n j + G n j) 0 0 N = block F 0 0 N + block G 0 0 N := by
    simp only [block,sum_add_distrib]
  rw [add,block_sum,block_sum] at le
  apply le.trans
  apply add_le_add_right
  calc
    _ ≤ ∑ _d ∈ T, block (fun n j => (digit n j:ℝ)) 0 0 N := by
      apply sum_le_sum
      intro d _
      simp only [block,Nat.zero_add]
      exact sum_le_sum (fun n _ => shifted_odd n d)
    _ = _ := by simp

theorem word_probability_error {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (T : Finset ℕ) (v : ℕ → Bool) :
    Tendsto (fun N => block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 N /
      area N) atTop (𝓝 0) := by
  let χ (S : Finset ℕ) (N : ℕ) := block (fun n j => |∫ ω, character S (fun i => C i ω) n j ∂μ|) 0 0 N
  let B := T.powerset.erase ∅
  have chars (S : Finset ℕ) (hS : S ∈ B) :
      Tendsto (fun N => χ S N / area N) atTop (𝓝 0) :=
    character_decay μ p hp hp' C hm hi h S (Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS))
  have tc : Tendsto (fun N => ∑ S ∈ B, χ S N / area N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum B chars
  have topBound :=  tc.add (PascalResidues.odd_density.const_mul (T.card:ℝ))
  simp only [mul_zero,add_zero] at topBound
  apply squeeze_zero (fun N => div_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) (area_nonneg N)) _ topBound
  intro N
  have le := div_le_div_of_nonneg_right (word_global μ C hm T v N) (area_nonneg N)
  rw [add_div,sum_div,mul_div_assoc] at le
  exact le

/-- The expected frequency of every prescribed finite pattern of 0 and 2
modulo four tends to the fair Bernoulli probability, for every 0 < p < 1. -/
theorem word_frequency {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (T : Finset ℕ) (v : ℕ → Bool) :
    Tendsto (fun N => block (wordProb μ C T v) 0 0 N / area N) atTop (𝓝 (1/(2:ℝ)^T.card)) := by
  let L := 1/(2:ℝ)^T.card
  have close := word_probability_error μ p hp hp' C hm hi h T v
  rw [Metric.tendsto_atTop] at close ⊢
  intro e he
  obtain ⟨K,hK⟩ := close e he
  refine ⟨max 1 K,fun N hn => ?_⟩
  have hn' : 0 < N := by omega
  have pos : 0 < area N := by unfold area; positivity
  have small := hK N (by omega)
  have non : 0 ≤ block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 N :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg non pos.le)] at small
  have cst : block (fun _ _ => L) 0 0 N = L * area N := by
    rw [← PascalResidues.block_ones N]
    simp only [block,mul_sum,mul_one]
  rw [Real.dist_eq]
  change |block (wordProb μ C T v) 0 0 N / area N - L| < e
  rw [show block (wordProb μ C T v) 0 0 N/area N-L =
    (block (wordProb μ C T v) 0 0 N-block (fun _ _ => L) 0 0 N)/area N by rw [cst]; field_simp,
    abs_div,abs_of_pos pos]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right _ pos.le) small
  simp only [block,Nat.zero_add,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))

end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalBinary PascalCover PascalDensity
open scoped Topology
namespace PascalBlock

/-- A quantitative estimate uniform in the span and number of tested offsets. -/
theorem word_dyadic_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (T : Finset ℕ) (v : ℕ → Bool) (w : ℕ) (span : ∀ i ∈ T, i ≤ w) (s k : ℕ) :
    block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 (2^k) ≤
      2^T.card*(((2:ℝ)^s+w+1)*(k+1)*(max 3 (2*(1+|1-2*p|)))^k+(w/(2:ℝ)^s)*4^k)
      + T.card*3^k := by
  let q := |1-2*p|
  have hq : 0 ≤ q := abs_nonneg _
  have qlt : q < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  let U := ((2:ℝ)^s+w+1)*(k+1)*(max 3 (2*(1+q)))^k+(w/(2:ℝ)^s)*4^k
  have pos : 0 ≤ U := by dsimp [U]; positivity
  let B := T.powerset.erase ∅
  let χ (S : Finset ℕ) (n j : ℕ) := |∫ ω, character S (fun i => C i ω) n j ∂μ|
  have val (S : Finset ℕ) (mem : S ∈ B) : block (χ S) 0 0 (2^k) ≤ U := by
    have ne := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase mem)
    have sub : S ⊆ T := mem_powerset.mp (mem_of_mem_erase mem)
    have width (i : ℕ) (hi : i ∈ S) := span i (sub hi)
    have unit (n j : ℕ) : χ S n j ≤ 1 := by
      apply abs_integral_le_integral_abs.trans
      simp only [abs_character,integral_const,probReal_univ,smul_eq_mul,one_mul,le_refl]
    exact dyadic_cost (χ S) ne w width q hq qlt.le unit
      (fun m b r hw odd => character_bias S w width μ p hp.le hp'.le C hm hi h m b r hw odd)
      s k 0 0 (by decide) (by intro n hn j hj; simp)
  have sum := sum_le_sum (s := B) (fun S mem => val S mem)
  rw [sum_const,nsmul_eq_mul] at sum
  have card : B.card ≤ 2^T.card := by
    rw [← card_powerset]; exact card_le_card (erase_subset ..)
  have cap : (B.card:ℝ) ≤ (2:ℝ)^T.card := by exact_mod_cast card
  have count : block (fun n j => (digit n j:ℝ)) 0 0 (2^k)=(3:ℝ)^k := by
    have a := PascalResidues.weight_sum k
    simpa [block,weight] using (show (∑ n ∈ range (2^k), (weight n:ℝ)) = (3:ℝ)^k by exact_mod_cast a)
  have main := word_global μ C hm T v (2^k)
  rw [count] at main
  exact main.trans (add_le_add_left (sum.trans (mul_le_mul_of_nonneg_right cap pos)) _)
end PascalBlock

#print axioms PascalBlock.word_probability_error
#print axioms PascalBlock.word_frequency
#print axioms PascalBlock.word_dyadic_bound
