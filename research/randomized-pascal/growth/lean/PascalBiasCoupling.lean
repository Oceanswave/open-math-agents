import Mathlib

namespace PascalBiasCoupling

/-- Average a function of a finite row of independent Bernoulli coins. -/
def average (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => p*average p n (fun v => f (true::v)) +
               (1-p)*average p n (fun v => f (false::v))

/-- Each coordinate change from tails to heads has the indicated upper bound. -/
def controls : List ℝ → (List Bool → ℝ) → Prop
  | [], _ => True
  | d::ds, f => (∀ v : List Bool, v.length=ds.length → f (true::v)-f (false::v) ≤ d) ∧
      ∀ b, controls ds (fun v => f (b::v))

private theorem average_sub {p d : ℝ} (hp : 0≤p) (hp' : p≤1) (n : ℕ)
    (f g : List Bool → ℝ) (h : ∀ v : List Bool, v.length=n → f v-g v≤d) :
    average p n f-average p n g≤d := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have child (b : Bool) := ih (fun v => f (b::v)) (fun v => g (b::v))
      (fun v hv => h (b::v) (by simp [hv]))
    simp only [average]
    linarith only [mul_le_mul_of_nonneg_left (child true) hp,
      mul_le_mul_of_nonneg_left (child false) (sub_nonneg.mpr hp')]

/-- One-sided comparison for changing all biases, with the sum of coordinate costs. -/
theorem compare {p q : ℝ} (hp : 0≤p) (hpq : p≤q) (hq : q≤1)
    (ds : List ℝ) (f : List Bool → ℝ) (h : controls ds f) :
    average q ds.length f-average p ds.length f ≤ (q-p)*ds.sum := by
  induction ds generalizing f with
  | nil => simp [average]
  | cons d ds ih =>
    obtain ⟨first,rest⟩ := h
    have ht (b : Bool) := ih (fun v => f (b::v)) (rest b)
    have hd := average_sub (hp.trans hpq) hq ds.length
      (fun v => f (true::v)) (fun v => f (false::v)) first
    simp only [List.length_cons,average,List.sum_cons]
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hpq),
      mul_le_mul_of_nonneg_left (ht true) hp,
      mul_le_mul_of_nonneg_left (ht false) (show 0≤1-p by linarith)]

/-- Paying the bias-change cost with the ordinary row mass gives a corrected potential. -/
theorem corrected_step {m A r S T P Q : ℝ} (hA : 0≤A) (hm : A < m) (hr : r≤2)
    (lower : m*S≤P) (drift : r*P ≤ Q+A*(2*S-T)) :
    ((r*m-2*A)/(m-A))*(P-A*S) ≤ Q-A*T := by
  have h : 0 ≤ (m-A)*(Q+A*(2*S-T)-r*P) + (2-r)*A*(P-m*S) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr drift))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hA) (sub_nonneg.mpr lower))
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hm)]
  linarith only [h]

theorem rate_gt_one {m A r : ℝ} (hm : A < m) (gain : A < m*(r-1)) :
    1 < (r*m-2*A)/(m-A) := by
  apply (lt_div_iff₀ (sub_pos.mpr hm)).mpr
  linarith only [gain]

/-- At these exact constants the corrected potential grows strictly below 73/400. -/
theorem certified_rate {p : ℝ} (lo : 12888394348/70629888123 < p) (hi : p≤73/400) :
    let A := (73/400-p)*211895390/(1-p)
    1 < ((10001/10000)*57256310-2*A)/(57256310-A) := by
  dsimp only
  have hp : 0<1-p := by linarith
  have hA : (73/400-p)*211895390/(1-p)<57256310*((10001/10000:ℝ)-1) := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [lo]
  apply rate_gt_one _ hA
  linarith only [hA]

/-- At these exact constants the corrected potential grows strictly below 9/50. -/
theorem certified_rate_018 {p : ℝ} (lo : 1737590360661/9654471777361 < p) (hi : p≤9/50) :
    let A := (9/50-p)*203257546/(1-p)
    1 < ((10001/10000)*(1046630556/19)-2*A)/((1046630556/19)-A) := by
  dsimp only
  have hp : 0<1-p := by linarith
  have hA : (9/50-p)*203257546/(1-p)<(1046630556/19)*((10001/10000:ℝ)-1) := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [lo]
  apply rate_gt_one _ hA
  linarith only [hA]

/-- The four-site certificate at 71/400 gives the following open lower endpoint. -/
theorem certified_rate_01775 {p : ℝ} (lo : 23084897229377/130071719125877 < p)
    (hi : p ≤ 71/400) :
    let A := (71/400-p)*6503758170/(1-p)
    1 < ((10001/10000)*(3444274123/2)-2*A)/((3444274123/2)-A) := by
  dsimp only
  have hp : 0 < 1-p := by linarith
  have hA : (71/400-p)*6503758170/(1-p) < (3444274123/2)*((10001/10000:ℝ)-1) := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [lo]
  apply rate_gt_one _ hA
  linarith only [hA]

/-- A balanced four-site linear correction cancels whenever all four translates
have the same total mass. Zero padding supplies this identity for a finite row. -/
theorem balanced_row {ι : Type*} [Fintype ι] (w a b c d : ι → ℝ)
    (m t S : ℝ) (ha : ∑ i, a i = S) (hb : ∑ i, b i = S)
    (hc : ∑ i, c i = S) (hd : ∑ i, d i = S)
    (h : ∀ i, m*(a i+b i+c i+d i)+t*(a i+d i-b i-c i) ≤ w i) :
    4*m*S ≤ ∑ i, w i := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ha, hb, hc, hd] at hh
  linarith only [hh]

/-- The balanced mass bound and compatible slopes give a stronger growth rate. -/
theorem certified_rate_balanced {p : ℝ} (lo : 1919694570033/10816559041283 < p)
    (hi : p ≤ 71/400) :
    let A := (71/400-p)*6490113900/(1-p)
    1 < ((10001/10000)*1784752302-2*A)/(1784752302-A) := by
  dsimp only
  have hp : 0 < 1-p := by linarith
  have hA : (71/400-p)*6490113900/(1-p) < 1784752302*((10001/10000:ℝ)-1) := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [lo]
  apply rate_gt_one _ hA
  linarith only [hA]

#print axioms balanced_row
#print axioms certified_rate_balanced
#print axioms certified_rate_01775
#print axioms certified_rate_018
#print axioms compare
#print axioms corrected_step
#print axioms certified_rate
end PascalBiasCoupling
