import Mathlib

/-! Reciprocal mass and logarithmic drift for a finite Bernoulli row update. -/
namespace PascalReciprocal
open MeasureTheory
open scoped Interval

/-- Each weight is a possible contribution from a fresh head. -/
noncomputable def inverseAverage (p a : ℝ) : List ℝ → ℝ
  | [] => a⁻¹
  | w :: ws => p * inverseAverage p (a+w) ws + (1-p) * inverseAverage p a ws

noncomputable def generating (p x : ℝ) (ws : List ℝ) : ℝ :=
  (ws.map fun w => 1-p+p*x^w).prod

private theorem generating_cons (p x w : ℝ) (ws : List ℝ) :
    generating p x (w::ws) = (1-p+p*x^w)*generating p x ws := rfl

private theorem continuous_generating (p : ℝ) (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w) :
    Continuous (fun x : ℝ => generating p x ws) := by
  induction ws with
  | nil => exact continuous_const
  | cons w ws ih =>
    simp only [generating_cons]
    have hw := h w List.mem_cons_self
    exact (continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hw))).mul
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

private theorem integral_power (z : ℝ) (hz : 0 ≤ z) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ z) = (1+z)⁻¹ := by
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]
  ring

theorem integral_inverse (p z : ℝ) (ws : List ℝ) (hz : 0 ≤ z)
    (h : ∀ w ∈ ws, 0 ≤ w) :
    inverseAverage p (1+z) ws = ∫ x in (0 : ℝ)..1, x^z * generating p x ws := by
  induction ws generalizing z with
  | nil => simpa [inverseAverage, generating] using (integral_power z hz).symm
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have hh : ∀ v ∈ ws, 0 ≤ v := fun v hv => h v (List.mem_cons_of_mem _ hv)
    have int (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable
        (fun x : ℝ => x^s * generating p x ws) volume 0 1 :=
      ((Real.continuous_rpow_const hs).mul (continuous_generating p ws hh)).intervalIntegrable _ _
    rw [inverseAverage, add_assoc, ih (z+w) (by linarith) hh, ih z hz hh,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((int _ (add_nonneg hz hw)).const_mul _)
        ((int _ hz).const_mul _)]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hx).1
    dsimp only
    rw [Real.rpow_add_of_nonneg hx' hz hw, generating_cons]
    ring

private theorem generating_bound (p x : ℝ) (ws : List ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hw : ∀ w ∈ ws, w ∈ Set.Icc (0:ℝ) 1) :
    generating p x ws ≤ (1-p+p*x)^ws.sum := by
  have base : 0 ≤ 1-p+p*x := add_nonneg (sub_nonneg.mpr hp') (mul_nonneg hp.le hx)
  induction ws with
  | nil => simp [generating]
  | cons w ws ih =>
    have h := hw w List.mem_cons_self
    have tail := fun v (hv : v ∈ ws) => hw v (List.mem_cons_of_mem _ hv)
    have j := (Real.concaveOn_rpow h.1 h.2).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
      (show x ∈ Set.Ici 0 from hx) (sub_nonneg.mpr hp') hp.le (sub_add_cancel 1 p)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at j
    rw [generating_cons, List.sum_cons, Real.rpow_add_of_nonneg base h.1
      (List.sum_nonneg fun v hv => (tail v hv).1)]
    exact (mul_le_mul_of_nonneg_left (ih tail)
      (add_nonneg (sub_nonneg.mpr hp') (mul_nonneg hp.le (Real.rpow_nonneg hx _)))).trans
      (mul_le_mul_of_nonneg_right j (Real.rpow_nonneg base _))

/-- For weights bounded by one, the expected reciprocal has an explicit upper bound.
The deterministic term one is at least as large as every individual weight. -/
theorem reciprocal_bound (p : ℝ) (ws : List ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hw : ∀ w ∈ ws, w ∈ Set.Icc (0:ℝ) 1) :
    p*(1+ws.sum)*inverseAverage p 1 ws ≤ 1-(1-p)^(ws.sum+1) := by
  have hws : 0 ≤ ws.sum := List.sum_nonneg fun w h => (hw w h).1
  have h0 := integral_inverse p 0 ws (by norm_num) (fun w h => (hw w h).1)
  simp only [add_zero, Real.rpow_zero, one_mul] at h0
  have hInt := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) (by norm_num)
    ((continuous_generating p ws (fun w h => (hw w h).1)).intervalIntegrable _ _)
    (((Real.continuous_rpow_const hws).comp
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    (fun x (hx : x ∈ Set.Icc (0:ℝ) 1) => generating_bound p x ws hp hp' hx.1 hw)
  have hh := mul_le_mul_of_nonneg_left hInt hp.le
  rw [← h0] at hh
  change p * inverseAverage p 1 ws ≤ p * ∫ x in (0:ℝ)..1, (1-p+p*x)^ws.sum at hh
  have changeVar := intervalIntegral.mul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
    (f := fun x : ℝ => x^ws.sum) p (1-p)
  simp only [mul_zero, add_zero, mul_one, sub_add_cancel] at changeVar
  rw [changeVar, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow] at hh
  have h := (le_div_iff₀ (show 0 < ws.sum+1 by linarith)).mp hh
  linarith only [h]

/-- A logarithm lower bound that uses both the arithmetic and reciprocal
means. It is calibrated at one and is valid up to the deterministic cap. -/
theorem log_minorant (p x : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hx : 0 < x)
    (cap : p*x ≤ 1) :
    p*(x-1)+(1-x⁻¹) ≤ (1+p)*Real.log x := by
  let f (y : ℝ) := (1+p)*Real.log y - p*(y-1) - (1-y⁻¹)
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f ((y-1)*(1-p*y)/y^2) y := by
    have h := (((Real.hasDerivAt_log hy.ne').const_mul (1+p)).sub
      (((hasDerivAt_id y).sub_const 1).const_mul p)).sub
      ((hasDerivAt_inv hy.ne').const_sub 1)
    change HasDerivAt (fun y : ℝ => (1+p)*Real.log y-p*(y-1)-(1-y⁻¹)) _ y
    convert h using 1 <;> try rfl
    field_simp [hy.ne']
    ring
  have h1 : f 1 = 0 := by simp [f]
  suffices h : f 1 ≤ f x by rw [h1] at h; dsimp only [f] at h; linarith
  rcases le_total x 1 with h | h
  · have pos (y : ℝ) (hy : y ∈ Set.Icc x 1) := hx.trans_le hy.1
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      (fun y hy => (hd y (pos y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (pos y (interior_subset hy))).differentiableAt.differentiableWithinAt)
      _ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    intro y hy
    have hy' := interior_subset hy
    rw [(hd y (pos y hy')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy'.2)
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hy'.2 hp.le).trans (by simpa using hp'))))
      (sq_nonneg _)
  · have pos (y : ℝ) (hy : y ∈ Set.Icc 1 x) : 0 < y := zero_lt_one.trans_le hy.1
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
      (fun y hy => (hd y (pos y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (pos y (interior_subset hy))).differentiableAt.differentiableWithinAt)
      _ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    intro y hy
    have hy' := interior_subset hy
    rw [(hd y (pos y hy')).deriv]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hy'.1)
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hy'.2 hp.le).trans cap))) (sq_nonneg _)

/-- The total variation term transfers tomorrow's variation into today's log drift. -/
theorem compensated_drift (q t v l : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (log_step : Real.log (2*q)+(1-q)/(1+q)*t ≤ l)
    (var_step : q*(1-q)*(1-t) ≤ v) :
    let c := (1-q)/((1+q)*(1+q*(1-q)))
    Real.log (2*q)+c*q*(1-q) ≤ l+c*(v-t) := by
  dsimp only
  have h := mul_le_mul_of_nonneg_left var_step
    (show 0 ≤ (1-q)/((1+q)*(1+q*(1-q))) by
      exact div_nonneg (sub_nonneg.mpr hq')
        (mul_nonneg (by linarith) (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')])))
  have eqn : (1-q)/(1+q) =
      (1-q)/((1+q)*(1+q*(1-q)))*(1+q*(1-q)) := by
    have h' : 0 < 1+q*(1-q) := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]
    field_simp
  rw [eqn] at log_step
  linarith only [h, log_step]

theorem positive_at_093 : (1:ℝ)/10000 < Real.log (93/100) +
    ((1-93/200)/((1+93/200)*(1+(93/200)*(1-93/200))))*(93/200)*(1-93/200) := by
  have h := Real.sum_le_exp_of_nonneg (x := (7265:ℝ)/100000) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h' : (100:ℝ)/93 < Real.exp (7265/100000) := by linarith only [h]
  have h'' := Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 100/93) |>.2 h'
  rw [show (100:ℝ)/93=(93/100)⁻¹ by norm_num, Real.log_inv] at h''
  linarith only [h'']

/-- A finite weighted average of cumulative Bernoulli increments. -/
noncomputable def evaluate (p : ℝ) : List ℝ → ℝ → (ℝ → ℝ) →ₗ[ℝ] ℝ
  | [], a => LinearMap.proj a
  | w :: ws, a => p • evaluate p ws (a+w) + (1-p) • evaluate p ws a

private theorem eval_cons (p a w : ℝ) (ws : List ℝ) (f : ℝ → ℝ) :
    evaluate p (w::ws) a f = p*evaluate p ws (a+w) f+(1-p)*evaluate p ws a f := rfl

private theorem eval_const (p k a : ℝ) (ws : List ℝ) :
    evaluate p ws a (fun _ => k) = k := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => rw [eval_cons, ih, ih]; ring

private theorem eval_id (p a : ℝ) (ws : List ℝ) :
    evaluate p ws a id = a+p*ws.sum := by
  induction ws generalizing a with
  | nil => simp [evaluate]
  | cons w ws ih => rw [eval_cons, ih, ih, List.sum_cons]; ring

private theorem eval_inverse (p a : ℝ) (ws : List ℝ) :
    evaluate p ws a (fun z => (1+z)⁻¹) = inverseAverage p (1+a) ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => rw [eval_cons, ih, ih, inverseAverage, add_assoc]

private theorem eval_mono (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ws : List ℝ)
    (hw : ∀ w ∈ ws, 0 ≤ w) (f g : ℝ → ℝ) (h : ∀ z ∈ Set.Icc a (a+ws.sum), f z ≤ g z) :
    evaluate p ws a f ≤ evaluate p ws a g := by
  induction ws generalizing a with
  | nil => exact h a (by simp)
  | cons w ws ih =>
    have hws := fun v (hv : v ∈ ws) => hw v (List.mem_cons_of_mem _ hv)
    have hpos := hw w List.mem_cons_self
    rw [eval_cons, eval_cons]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _ hws ?_) hp)
      (mul_le_mul_of_nonneg_left (ih _ hws ?_) (sub_nonneg.mpr hp'))
    all_goals intro z hz; apply h; simp only [Set.mem_Icc, List.sum_cons] at *; constructor <;> linarith

/-- Conditional log mass growth for normalized adjacent-pair weights. The
fraction of row mass contributed by half the total variation is 1/(1+sum ws). -/
theorem expected_log_ratio (p : ℝ) (ws : List ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hw : ∀ w ∈ ws, w ∈ Set.Icc (0:ℝ) 1) :
    Real.log (2*p) + (1-p)/(1+p)/(1+ws.sum) ≤
      evaluate p ws 0 (fun z => Real.log (2*(1+z)/(1+ws.sum))) := by
  let B := 1+ws.sum
  have hws := fun w (h : w ∈ ws) => (hw w h).1
  have hB : 0 < B := by dsimp [B]; linarith [List.sum_nonneg hws]
  let A := evaluate p ws 0
  let one : ℝ → ℝ := fun _ => 1
  let J : ℝ → ℝ := fun z => (1+z)⁻¹
  let L : ℝ → ℝ := fun z => Real.log (2*(1+z)/B)
  have pts : ∀ z ∈ Set.Icc 0 (0+ws.sum),
      (show ℝ → ℝ from (p/(p*B)) • (one+(id : ℝ → ℝ)) - p • one + one - (p*B) • J) z ≤
      (show ℝ → ℝ from (1+p) • (L - Real.log (2*p) • one)) z := by
    intro z hz
    have hz' : 0 < 1+z := by linarith [hz.1]
    have hPB : 0 < p*B := mul_pos hp hB
    have hcap : p*((1+z)/(p*B)) ≤ 1 := by
      rw [mul_div_assoc', div_le_iff₀ hPB]
      dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hz.2 hp.le]
    have h := log_minorant p _ hp hp' (div_pos hz' hPB) hcap
    have factor : (1+z)/(p*B) = (2*(1+z)/B)/(2*p) := by field_simp
    rw [factor, Real.log_div (by positivity) (by positivity)] at h
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one,L,J,id_eq]
    calc
      _ = p*((1+z)/(p*B)-1)+(1-((1+z)/(p*B))⁻¹) := by field_simp; ring
      _ ≤ _ := by rw [factor]; simpa only [mul_one] using h
  have he := eval_mono p 0 hp.le hp' ws hws _ _ pts
  change A _ ≤ A _ at he
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at he
  have hc : A one = 1 := eval_const p 1 0 ws
  have hi : A id = p*ws.sum := by simpa [A] using eval_id p 0 ws
  have hj : A J = inverseAverage p 1 ws := by simpa [A,J] using eval_inverse p 0 ws
  rw [hc,hi,hj] at he
  have small : p*B*inverseAverage p 1 ws ≤ 1 :=
    (reciprocal_bound p ws hp hp' hw).trans (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hp') _))
  change _ ≤ A L
  have hk : p/(p*B)*(1+p*ws.sum)-p = (1-p)/B := by dsimp [B] at *; field_simp; ring
  rw [mul_one p, hk] at he
  have hb : (0:ℝ) < 1+p := by linarith
  apply (le_of_mul_le_mul_left (a := 1+p) _ hb)
  change (1+p)*(Real.log (2*p)+(1-p)/(1+p)/B) ≤ _
  calc
    _ = (1+p)*Real.log (2*p)+(1-p)/B := by field_simp
    _ ≤ _ := by linarith only [he,small]

/-- Deterministic contribution of each rising edge in a zero-padded row. -/
noncomputable def rises (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | b :: xs => max 0 (b-a) + rises b xs

noncomputable def overlaps (a : ℝ) : List ℝ → List ℝ
  | [] => []
  | b :: xs => min a b :: overlaps b xs

/-- On a nonnegative row the final a in the empty case is the closing edge to zero. -/
noncomputable def variation (a : ℝ) : List ℝ → ℝ
  | [] => a
  | b :: xs => |b-a| + variation b xs

private theorem rises_nonneg (a : ℝ) (xs : List ℝ) : 0 ≤ rises a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact add_nonneg (le_max_left _ _) (ih b)

theorem mass_decomposition (a : ℝ) (xs : List ℝ) :
    (overlaps a xs).sum + rises a xs = xs.sum := by
  induction xs generalizing a with
  | nil => simp [overlaps,rises]
  | cons b xs ih =>
    simp only [overlaps,rises,List.sum_cons]
    rcases le_total a b with h | h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
      linarith only [ih b]
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
      linarith only [ih b]

theorem variation_eq (a : ℝ) (xs : List ℝ) : variation a xs = a+2*rises a xs := by
  induction xs generalizing a with
  | nil => simp [variation,rises]
  | cons b xs ih =>
    rw [variation,rises,ih]
    rcases le_total a b with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring

private theorem entry_le_rises (a : ℝ) (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) :
    x ≤ a+rises a xs := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons b xs ih =>
    rw [rises]
    rcases List.mem_cons.mp hx with rfl | h
    · linarith [le_max_right 0 (x-a),rises_nonneg x xs]
    · linarith [ih b h, le_max_right 0 (b-a)]

private theorem overlap_bounds (a : ℝ) (xs : List ℝ) (ha : 0 ≤ a)
    (hn : ∀ x ∈ xs, 0 ≤ x) : ∀ w ∈ overlaps a xs, 0 ≤ w ∧ w ≤ a+rises a xs := by
  induction xs generalizing a with
  | nil => simp [overlaps]
  | cons b xs ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · constructor
      · exact le_min ha (hn b List.mem_cons_self)
      · exact (min_le_left _ _).trans (by linarith [rises_nonneg a (b::xs)])
    · have ht := ih b (hn b List.mem_cons_self)
        (fun x hx => hn x (List.mem_cons_of_mem _ hx)) w h
      rw [rises]
      exact ⟨ht.1, by linarith [ht.2,le_max_right 0 (b-a)]⟩

/-- Every finite nonnegative row of positive mass supplies admissible Bernoulli
weights. Their normalization identifies 1/(1+sum weights) with half the
variation divided by the row mass. -/
theorem row_weights (xs : List ℝ) (hm : 0 < xs.sum) (hn : ∀ x ∈ xs, 0 ≤ x) :
    let T := rises 0 xs
    let ws := (overlaps 0 xs).map (·/T)
    0 < T ∧ (∀ w ∈ ws, w ∈ Set.Icc (0:ℝ) 1) ∧
      T*(1+ws.sum) = xs.sum ∧ variation 0 xs = 2*T := by
  dsimp only
  have ht : 0 < rises 0 xs := by
    by_contra! hh
    have hzero : ∀ x ∈ xs, x = 0 := fun x hx => le_antisymm
      (by linarith [entry_le_rises 0 xs x hx]) (hn x hx)
    have vanishes (ys : List ℝ) (h : ∀ x ∈ ys, x = 0) : ys.sum = 0 := by
      induction ys with
      | nil => rfl
      | cons y ys ih => rw [List.sum_cons, h y List.mem_cons_self,
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]
    linarith [vanishes xs hzero]
  refine ⟨ht, ?_, ?_, by simpa using variation_eq 0 xs⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have h := overlap_bounds 0 xs le_rfl hn v hv
    exact ⟨div_nonneg h.1 ht.le, (div_le_one ht).mpr (by simpa using h.2)⟩
  · have scale (us : List ℝ) : (us.map (·/rises 0 xs)).sum = us.sum / rises 0 xs := by
      induction us with
      | nil => simp
      | cons u us ih => simp [ih,add_div]
    rw [scale]
    field_simp
    linarith only [mass_decomposition 0 xs]

#print axioms row_weights

/-- Lower bound on the almost-sure logarithmic growth rate in the accompanying
martingale argument. -/
noncomputable def growth (p : ℝ) :=
  Real.log (2*p) + p*(1-p)^2/((1+p)*(1+p*(1-p)))

theorem growth_monotone : MonotoneOn growth (Set.Ioc 0 1) := by
  have derivation (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
      HasDerivAt growth
        ((p^4*((p-1)^2+1) + p*(5-3*p^2)+1) /
          (p*(1+p)^2*(1+p*(1-p))^2)) p := by
    have hd : 0 < 1+p*(1-p) := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1)]
    have hsum : 0 < 1+p := by linarith
    unfold growth
    convert (((hasDerivAt_id p).const_mul 2).log (by positivity)).add
      ((((hasDerivAt_id p).mul (((hasDerivAt_id p).const_sub 1).pow 2))).div
        (((hasDerivAt_id p).const_add 1).mul (((hasDerivAt_id p).mul
          ((hasDerivAt_id p).const_sub 1)).const_add 1))
        (by dsimp; positivity)) using 1 <;> try rfl
    dsimp
    field_simp [hp.ne', hsum.ne', hd.ne']
    ring
  have ds (p : ℝ) (h : p ∈ Set.Ioc (0:ℝ) 1) := derivation p h.1 h.2
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (fun p h => (ds p h).continuousAt.continuousWithinAt)
    (fun p h => (ds p (interior_subset h)).differentiableAt.differentiableWithinAt)
  intro p h
  have hp := (interior_subset h : p ∈ Set.Ioc (0:ℝ) 1)
  rw [(ds p hp).deriv]
  have hs : p^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1+p by linarith [hp.1])]
  apply div_nonneg _ (by positivity [hp.1])
  nlinarith only [mul_nonneg (show 0 ≤ p^4 by positivity)
    (show 0 ≤ (p-1)^2+1 by positivity), mul_nonneg hp.1.le (show 0 ≤ 5-3*p^2 by linarith)]

theorem growth_lower {p : ℝ} (h : 93/200 ≤ p) (h1 : p ≤ 1) :
    1/10000 < growth p := by
  have h0 : (0:ℝ) < 93/200 := by norm_num
  apply lt_of_lt_of_le _ (growth_monotone ⟨h0,by norm_num⟩ ⟨h0.trans_le h,h1⟩ h)
  unfold growth
  have hh := positive_at_093
  norm_num at hh ⊢
  exact hh

theorem fair_growth : growth (1/2) = 1/15 := by norm_num [growth]

/-- Low and high choices for the rolling adjacent pairs, with the final zero pad. -/
noncomputable def choices (a : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => [(a,a)]
  | b::xs => (|a-b|,a+b) :: choices b xs

private def width (a : ℝ × ℝ) := a.2-a.1

private noncomputable def gap (p : ℝ) (a b : ℝ × ℝ) :=
  (1-p)^2*|a.1-b.1| + p*(1-p)*|a.2-b.1| + p*(1-p)*|a.1-b.2| + p^2*|a.2-b.2|

/-- Sum the expected absolute differences of adjacent independent outputs. -/
noncomputable def expectedVariation (p : ℝ) (prior : ℝ × ℝ) : List (ℝ × ℝ) → ℝ
  | [] => gap p prior (0,0)
  | b::xs => gap p prior b + expectedVariation p b xs

private theorem gap_lower (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (a b : ℝ × ℝ) :
    p*(1-p)*(width a+width b) ≤ gap p a b := by
  have prod := mul_nonneg hp (sub_nonneg.mpr hp')
  have core := mul_le_mul_of_nonneg_left
    (show width a+width b ≤ |a.2-b.1|+|a.1-b.2| by
      dsimp [width]; linarith [le_abs_self (a.2-b.1),neg_le_abs (a.1-b.2)]) prod
  dsimp [gap]
  linarith only [core,mul_nonneg (sq_nonneg (1-p)) (abs_nonneg (a.1-b.1)),
    mul_nonneg (sq_nonneg p) (abs_nonneg (a.2-b.2))]

private theorem variation_from_widths (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    p*(1-p)*(width a+2*(xs.map width).sum) ≤ expectedVariation p a xs := by
  induction xs generalizing a with
  | nil => simpa [expectedVariation,width] using gap_lower p hp hp' a (0,0)
  | cons b xs ih =>
    simp only [List.map_cons,List.sum_cons,expectedVariation]
    linarith only [gap_lower p hp hp' a b,ih b]

private theorem widths_overlap (a : ℝ) (xs : List ℝ) :
    ((choices a xs).map width).sum = 2*(overlaps a xs).sum := by
  induction xs generalizing a with
  | nil => simp [choices,overlaps,width]
  | cons b xs ih =>
    simp only [choices,List.map_cons,List.sum_cons,overlaps,ih,width]
    rcases le_total a b with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem fresh_variation (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List ℝ) :
    4*p*(1-p)*(xs.sum-rises 0 xs) ≤ expectedVariation p (0,0) (choices 0 xs) := by
  have h := variation_from_widths p hp hp' (0,0) (choices 0 xs)
  rw [widths_overlap, show width (0,0)=0 by simp [width], zero_add,
    show (overlaps 0 xs).sum = xs.sum-rises 0 xs by linarith only [mass_decomposition 0 xs] ] at h
  linarith only [h]

/-- A lower bound for the expected logarithm holds at every time from the unit
seed, since its normalized variation is already maximal. -/
theorem accumulated_log (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (L t : ℕ → ℝ)
    (seed : L 0 = 0) (flat : t 0 = 1) (top : ∀ n, t n ≤ 1)
    (step : ∀ n, growth p ≤ (L (n+1)-L n) +
      (1-p)/((1+p)*(1+p*(1-p)))*(t (n+1)-t n)) :
    ∀ n : ℕ, n*growth p ≤ L n := by
  let c := (1-p)/((1+p)*(1+p*(1-p)))
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp')
    (mul_nonneg (by linarith) (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hp')]))
  have bound (n : ℕ) : n*growth p ≤ L n + c*(t n-1) := by
    induction n with
    | zero => simp [flat,seed]
    | succ n ih =>
      have hs := step n
      change _ ≤ _ + c*_ at hs
      push_cast
      linarith only [hs,ih]
  intro n
  linarith only [bound n, mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (top n))]

#print axioms fresh_variation
#print axioms accumulated_log
#print axioms growth_lower
#print axioms fair_growth
#print axioms reciprocal_bound
#print axioms log_minorant
#print axioms compensated_drift
#print axioms positive_at_093
#print axioms expected_log_ratio
end PascalReciprocal
