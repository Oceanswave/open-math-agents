import Pascal199Bias
import Pascal199Coercive

namespace Pascal199Stationarity
open Finset MeasureTheory OMA.S_mo_479618 Pascal199Observable Pascal199Bias

abbrev Quad := Fin 4 → ℕ
abbrev Test := ℕ → ℕ → ℕ → ℝ

noncomputable def energy : Test := fun a b c => observable false a b c
noncomputable def flux : Test := fun a b c => observable true a b c
def left (f : Test) (x : Quad) := f (x 0) (x 1) (x 2)
def right (f : Test) (x : Quad) := f (x 1) (x 2) (x 3)

/-- Average of a test on the triple of children of a fixed parent quadruple. -/
noncomputable def update (p : ℝ) (f : Test) (x : Quad) :=
  ∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p) *
    f (combine (v 0) (x 0) (x 1)) (combine (v 1) (x 1) (x 2)) (combine (v 2) (x 2) (x 3))

private theorem pointwise (hc : Controls) (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1) (x : Quad) :
    (10001/20000:ℝ)*(left energy x + 2*left flux x + (right energy x-2*right flux x)) ≤
    update p energy x := by
  have h := cube hc p hp hp' (x 0) (x 1) (x 2) (x 3)
  have total : (∑ v : Fin 3 → Bool, ∏ i, if v i then p else 1-p) = 1 := by
    have e := PascalBias.cube_eq p (fun _ _ _ => 1)
    simp only [mul_one] at e
    rw [← e]
    norm_num [Fin.sum_univ_succ,PascalBias.outcome,PascalMasks.headBit]
    ring
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,total,one_mul,sub_nonneg] at h
  exact h

/-- Equal expected potential on both translates and the children, together with
equal expected flux on the two translates, forces the first parent to have mean zero. -/
theorem mean_zero_of_balance (hc : Controls) (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (μ : Measure Quad) (a : Integrable (fun x : Quad => (x 0:ℝ)) μ)
    (el : Integrable (left energy) μ) (er : Integrable (right energy) μ)
    (fl : Integrable (left flux) μ) (fr : Integrable (right flux) μ)
    (ey : Integrable (update p energy) μ)
    (spaceE : ∫ x, right energy x ∂μ = ∫ x, left energy x ∂μ)
    (spaceF : ∫ x, right flux x ∂μ = ∫ x, left flux x ∂μ)
    (timeE : ∫ x, update p energy x ∂μ = ∫ x, left energy x ∂μ) :
    ∫ x : Quad, (x 0:ℝ) ∂μ = 0 := by
  have il : Integrable (fun x => left energy x + 2*left flux x) μ := el.add (fl.const_mul 2)
  have ir : Integrable (fun x => right energy x - 2*right flux x) μ := er.sub (fr.const_mul 2)
  have h := integral_mono ((il.add ir).const_mul (10001/20000)) ey (pointwise hc p hp hp')
  change (∫ x, (10001/20000:ℝ)*(left energy x+2*left flux x+(right energy x-2*right flux x)) ∂μ) ≤ _ at h
  rw [integral_const_mul,integral_add il ir,integral_add el (fl.const_mul 2),
    integral_sub er (fr.const_mul 2),integral_const_mul,integral_const_mul,spaceE,spaceF,timeE] at h
  have bound (x : Quad) : 30000*(x 0:ℝ) ≤ left energy x := by
    apply le_trans _ (Pascal199Coercive.coercive (x 0) (x 1) (x 2) (by positivity) (by positivity) (by positivity))
    have hb : (0:ℝ) ≤ x 1 := by positivity
    have hc' : (0:ℝ) ≤ x 2 := by positivity
    linarith
  have hl := integral_mono (a.const_mul 30000) el bound
  change (∫ x : Quad, 30000*(x 0:ℝ) ∂μ) ≤ _ at hl
  rw [integral_const_mul] at hl
  have hn : 0 ≤ ∫ x : Quad, (x 0:ℝ) ∂μ := integral_nonneg (fun _ => Nat.cast_nonneg _)
  linarith only [h,hl,hn]


private theorem integrable_observable (μ : Measure Quad) (flow : Bool) (a b c : Quad → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    Integrable (fun x => observable flow (a x) (b x) (c x)) μ := by
  have lin (i j k : ℤ) : Integrable (fun x => (i:ℝ)*a x+(j:ℝ)*b x+(k:ℝ)*c x) μ :=
    ((ha.const_mul i).add (hb.const_mul j)).add (hc.const_mul k)
  have terms (l : List Feature) : Integrable (fun x =>
      (l.map fun (i,j,k,w,f) =>
        (if flow then (f:ℝ) else w)*|i*a x+j*b x+k*c x| +
        (if flow then -(f:ℝ) else w)*|k*a x+j*b x+i*c x|).sum) μ := by
    induction l with
    | nil => simpa using (integrable_zero Quad ℝ μ)
    | cons h tail ih =>
      obtain ⟨i,j,k,w,f⟩ := h
      exact ((((lin i j k).abs.const_mul _).add ((lin k j i).abs.const_mul _)).add ih)
  cases flow
  · exact (((ha.add hc).const_mul 22758).add (terms features))
  · exact (((ha.const_mul (-9948)).add (hc.const_mul 9948)).add (terms features))

private theorem integrable_child (μ : Measure Quad)
    (coord : ∀ i, Integrable (fun x : Quad => (x i:ℝ)) μ)
    (head : Bool) (i j : Fin 4) :
    Integrable (fun x : Quad => (combine head (x i) (x j):ℝ)) μ := by
  have hm : Measurable (fun x : Quad => (combine head (x i) (x j):ℝ)) :=
    measurable_of_countable _
  apply ((coord i).add (coord j)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  simp only [Real.norm_eq_abs,Nat.abs_cast,Pi.add_apply]
  exact_mod_cast (show combine head (x i) (x j) ≤ x i + x j by
    cases head <;> simp [combine,Nat.dist] <;> omega)

/-- Finiteness of the four coordinate means suffices for all the integrability
requirements in the local balance inequality. -/
theorem finite_mean_balance (hc : Controls) (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (μ : Measure Quad) (coord : ∀ i, Integrable (fun x : Quad => (x i:ℝ)) μ)
    (spaceE : ∫ x, right energy x ∂μ = ∫ x, left energy x ∂μ)
    (spaceF : ∫ x, right flux x ∂μ = ∫ x, left flux x ∂μ)
    (timeE : ∫ x, update p energy x ∂μ = ∫ x, left energy x ∂μ) :
    ∫ x : Quad, (x 0:ℝ) ∂μ = 0 := by
  apply mean_zero_of_balance hc p hp hp' μ (coord 0)
  · exact integrable_observable μ false _ _ _ (coord 0) (coord 1) (coord 2)
  · exact integrable_observable μ false _ _ _ (coord 1) (coord 2) (coord 3)
  · exact integrable_observable μ true _ _ _ (coord 0) (coord 1) (coord 2)
  · exact integrable_observable μ true _ _ _ (coord 1) (coord 2) (coord 3)
  · apply integrable_finsetSum
    intro v _
    exact (integrable_observable μ false _ _ _ (integrable_child μ coord (v 0) 0 1)
      (integrable_child μ coord (v 1) 1 2) (integrable_child μ coord (v 2) 2 3)).const_mul _
  · exact spaceE
  · exact spaceF
  · exact timeE


abbrev Triple := ℕ × ℕ × ℕ

def front (x : Quad) : Triple := (x 0,x 1,x 2)
def back (x : Quad) : Triple := (x 1,x 2,x 3)
def child (v : Fin 3 → Bool) (x : Quad) : Triple :=
  (combine (v 0) (x 0) (x 1), combine (v 1) (x 1) (x 2), combine (v 2) (x 2) (x 3))
private def weight (p : ℝ) (v : Fin 3 → Bool) := ∏ i, if v i then p else 1-p
private def uncurryTest (f : Test) (t : Triple) := f t.1 t.2.1 t.2.2

/-- Distribution of the child triple obtained from a law on four parents and fresh Bernoulli coins. -/
noncomputable def childLaw (p : ℝ) (μ : Measure Quad) : Measure Triple :=
  ∑ v : Fin 3 → Bool, ENNReal.ofReal (weight p v) • μ.map (child v)

/-- Matching atomic frequencies for the left, right and updated triples force zero mean. -/
theorem zero_of_stationary_atoms (hc : Controls) (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (μ : Measure Quad) (coord : ∀ i, Integrable (fun x : Quad => (x i:ℝ)) μ)
    (shift : ∀ t : Triple, μ.map back {t} = μ.map front {t})
    (step : ∀ t : Triple, childLaw p μ {t} = μ.map front {t}) :
    ∫ x : Quad, (x 0:ℝ) ∂μ = 0 := by
  have hs := Measure.ext_of_singleton shift
  have ht := Measure.ext_of_singleton step
  have transfer (g : Quad → Triple) (f : Test) :
      (∫ t, uncurryTest f t ∂(μ.map g)) = ∫ x, uncurryTest f (g x) ∂μ :=
    integral_map_of_stronglyMeasurable (measurable_of_countable g) (measurable_of_countable _).stronglyMeasurable
  have spatial (f : Test) : (∫ x, right f x ∂μ) = ∫ x, left f x ∂μ := by
    change (∫ x, uncurryTest f (back x) ∂μ) = ∫ x, uncurryTest f (front x) ∂μ
    rw [← transfer back f,← transfer front f,hs]
  apply finite_mean_balance hc p hp hp' μ coord (spatial energy) (spatial flux)
  have ie (v : Fin 3 → Bool) : Integrable (fun x => uncurryTest energy (child v x)) μ :=
    integrable_observable μ false _ _ _ (integrable_child μ coord (v 0) 0 1)
      (integrable_child μ coord (v 1) 1 2) (integrable_child μ coord (v 2) 2 3)
  have im (v : Fin 3 → Bool) : Integrable (uncurryTest energy)
      (ENNReal.ofReal (weight p v) • μ.map (child v)) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).2 (ie v)
  have pos (v : Fin 3 → Bool) : 0 ≤ weight p v := by
    apply prod_nonneg
    intro i _
    split <;> linarith
  have eq := congrArg (fun ν : Measure Triple => ∫ t, uncurryTest energy t ∂ν) ht
  change (∫ t, uncurryTest energy t ∂(∑ v : Fin 3 → Bool, ENNReal.ofReal (weight p v) • μ.map (child v))) =
    ∫ t, uncurryTest energy t ∂(μ.map front) at eq
  rw [integral_finsetSum_measure (fun v _ => im v)] at eq
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (pos _),smul_eq_mul,transfer] at eq
  change (∫ x, ∑ v, weight p v * uncurryTest energy (child v x) ∂μ) = ∫ x, uncurryTest energy (front x) ∂μ
  rw [integral_finsetSum _ (fun v _ => (ie v).const_mul (weight p v))]
  simpa only [integral_const_mul] using eq

#print axioms zero_of_stationary_atoms
#print axioms finite_mean_balance
#print axioms mean_zero_of_balance
end Pascal199Stationarity
