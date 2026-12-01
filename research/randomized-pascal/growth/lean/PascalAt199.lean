import Pascal199Stationarity
import Pascal199Growth
import Pascal199Wiring_0_0
import Pascal199Wiring_0_1
import Pascal199Wiring_0_2
import Pascal199Wiring_0_3
import Pascal199Wiring_1_0
import Pascal199Wiring_1_1
import Pascal199Wiring_1_2
import Pascal199Wiring_1_3
import Pascal199Wiring_2_0
import Pascal199Wiring_2_1
import Pascal199Wiring_2_2
import Pascal199Wiring_2_3
import Pascal199Wiring_3_0
import Pascal199Wiring_3_1
import Pascal199Wiring_3_2
import Pascal199Wiring_3_3
import Pascal199Wiring_4_0
import Pascal199Wiring_4_1
import Pascal199Wiring_4_2
import Pascal199Wiring_4_3
import Pascal199Wiring_5_0
import Pascal199Wiring_5_1
import Pascal199Wiring_5_2
import Pascal199Wiring_5_3
import Pascal199Wiring_6_0
import Pascal199Wiring_6_1
import Pascal199Wiring_6_2
import Pascal199Wiring_6_3
import Pascal199Wiring_7_0
import Pascal199Wiring_7_1
import Pascal199Wiring_7_2
import Pascal199Wiring_7_3
import Pascal199Wiring_8_0
import Pascal199Wiring_8_1
import Pascal199Wiring_8_2
import Pascal199Wiring_8_3
import Pascal199Wiring_9_0
import Pascal199Wiring_9_1
import Pascal199Wiring_9_2
import Pascal199Wiring_9_3
import Pascal199Wiring_10_0
import Pascal199Wiring_10_1
import Pascal199Wiring_10_2
import Pascal199Wiring_10_3
import Pascal199Wiring_11_0
import Pascal199Wiring_11_1
import Pascal199Wiring_11_2
import Pascal199Wiring_11_3
import Pascal199Wiring_12_0
import Pascal199Wiring_12_1
import Pascal199Wiring_12_2
import Pascal199Wiring_12_3
import Pascal199Wiring_13_0
import Pascal199Wiring_13_1
import Pascal199Wiring_13_2
import Pascal199Wiring_13_3
import Pascal199Wiring_14_0
import Pascal199Wiring_14_1
import Pascal199Wiring_14_2
import Pascal199Wiring_14_3
import Pascal199Wiring_15_0
import Pascal199Wiring_15_1
import Pascal199Wiring_15_2
import Pascal199Wiring_15_3
import Pascal199Wiring_16_0
import Pascal199Wiring_16_1
import Pascal199Wiring_16_2
import Pascal199Wiring_16_3
import Pascal199Wiring_17_0
import Pascal199Wiring_17_1
import Pascal199Wiring_17_2
import Pascal199Wiring_17_3
import Pascal199Wiring_18_0
import Pascal199Wiring_18_1
import Pascal199Wiring_18_2
import Pascal199Wiring_18_3
import Pascal199Wiring_19_0
import Pascal199Wiring_19_1
import Pascal199Wiring_19_2
import Pascal199Wiring_19_3
import Pascal199Wiring_20_0
import Pascal199Wiring_20_1
import Pascal199Wiring_20_2
import Pascal199Wiring_20_3
import Pascal199Wiring_21_0
import Pascal199Wiring_21_1
import Pascal199Wiring_21_2
import Pascal199Wiring_21_3
import Pascal199Wiring_22_0
import Pascal199Wiring_22_1
import Pascal199Wiring_22_2
import Pascal199Wiring_22_3
import Pascal199Wiring_23_0
import Pascal199Wiring_23_1
import Pascal199Wiring_23_2
import Pascal199Wiring_23_3

/-! The expected row mass grows exponentially for every sum bias at least one fifth. -/
namespace RandomizedPascal199
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_479618

set_option maxHeartbeats 3000000 in
theorem controls : Pascal199Bias.Controls := by
  intro i k
  fin_cases i
  · fin_cases k
    · exact Pascal199Wiring_0_0.control
    · exact Pascal199Wiring_0_1.control
    · exact Pascal199Wiring_0_2.control
    · exact Pascal199Wiring_0_3.control
  · fin_cases k
    · exact Pascal199Wiring_1_0.control
    · exact Pascal199Wiring_1_1.control
    · exact Pascal199Wiring_1_2.control
    · exact Pascal199Wiring_1_3.control
  · fin_cases k
    · exact Pascal199Wiring_2_0.control
    · exact Pascal199Wiring_2_1.control
    · exact Pascal199Wiring_2_2.control
    · exact Pascal199Wiring_2_3.control
  · fin_cases k
    · exact Pascal199Wiring_3_0.control
    · exact Pascal199Wiring_3_1.control
    · exact Pascal199Wiring_3_2.control
    · exact Pascal199Wiring_3_3.control
  · fin_cases k
    · exact Pascal199Wiring_4_0.control
    · exact Pascal199Wiring_4_1.control
    · exact Pascal199Wiring_4_2.control
    · exact Pascal199Wiring_4_3.control
  · fin_cases k
    · exact Pascal199Wiring_5_0.control
    · exact Pascal199Wiring_5_1.control
    · exact Pascal199Wiring_5_2.control
    · exact Pascal199Wiring_5_3.control
  · fin_cases k
    · exact Pascal199Wiring_6_0.control
    · exact Pascal199Wiring_6_1.control
    · exact Pascal199Wiring_6_2.control
    · exact Pascal199Wiring_6_3.control
  · fin_cases k
    · exact Pascal199Wiring_7_0.control
    · exact Pascal199Wiring_7_1.control
    · exact Pascal199Wiring_7_2.control
    · exact Pascal199Wiring_7_3.control
  · fin_cases k
    · exact Pascal199Wiring_8_0.control
    · exact Pascal199Wiring_8_1.control
    · exact Pascal199Wiring_8_2.control
    · exact Pascal199Wiring_8_3.control
  · fin_cases k
    · exact Pascal199Wiring_9_0.control
    · exact Pascal199Wiring_9_1.control
    · exact Pascal199Wiring_9_2.control
    · exact Pascal199Wiring_9_3.control
  · fin_cases k
    · exact Pascal199Wiring_10_0.control
    · exact Pascal199Wiring_10_1.control
    · exact Pascal199Wiring_10_2.control
    · exact Pascal199Wiring_10_3.control
  · fin_cases k
    · exact Pascal199Wiring_11_0.control
    · exact Pascal199Wiring_11_1.control
    · exact Pascal199Wiring_11_2.control
    · exact Pascal199Wiring_11_3.control
  · fin_cases k
    · exact Pascal199Wiring_12_0.control
    · exact Pascal199Wiring_12_1.control
    · exact Pascal199Wiring_12_2.control
    · exact Pascal199Wiring_12_3.control
  · fin_cases k
    · exact Pascal199Wiring_13_0.control
    · exact Pascal199Wiring_13_1.control
    · exact Pascal199Wiring_13_2.control
    · exact Pascal199Wiring_13_3.control
  · fin_cases k
    · exact Pascal199Wiring_14_0.control
    · exact Pascal199Wiring_14_1.control
    · exact Pascal199Wiring_14_2.control
    · exact Pascal199Wiring_14_3.control
  · fin_cases k
    · exact Pascal199Wiring_15_0.control
    · exact Pascal199Wiring_15_1.control
    · exact Pascal199Wiring_15_2.control
    · exact Pascal199Wiring_15_3.control
  · fin_cases k
    · exact Pascal199Wiring_16_0.control
    · exact Pascal199Wiring_16_1.control
    · exact Pascal199Wiring_16_2.control
    · exact Pascal199Wiring_16_3.control
  · fin_cases k
    · exact Pascal199Wiring_17_0.control
    · exact Pascal199Wiring_17_1.control
    · exact Pascal199Wiring_17_2.control
    · exact Pascal199Wiring_17_3.control
  · fin_cases k
    · exact Pascal199Wiring_18_0.control
    · exact Pascal199Wiring_18_1.control
    · exact Pascal199Wiring_18_2.control
    · exact Pascal199Wiring_18_3.control
  · fin_cases k
    · exact Pascal199Wiring_19_0.control
    · exact Pascal199Wiring_19_1.control
    · exact Pascal199Wiring_19_2.control
    · exact Pascal199Wiring_19_3.control
  · fin_cases k
    · exact Pascal199Wiring_20_0.control
    · exact Pascal199Wiring_20_1.control
    · exact Pascal199Wiring_20_2.control
    · exact Pascal199Wiring_20_3.control
  · fin_cases k
    · exact Pascal199Wiring_21_0.control
    · exact Pascal199Wiring_21_1.control
    · exact Pascal199Wiring_21_2.control
    · exact Pascal199Wiring_21_3.control
  · fin_cases k
    · exact Pascal199Wiring_22_0.control
    · exact Pascal199Wiring_22_1.control
    · exact Pascal199Wiring_22_2.control
    · exact Pascal199Wiring_22_3.control
  · fin_cases k
    · exact Pascal199Wiring_23_0.control
    · exact Pascal199Wiring_23_1.control
    · exact Pascal199Wiring_23_2.control
    · exact Pascal199Wiring_23_3.control

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

/-- An explicit lower bound on the expected sum in every row. -/
theorem expected_row_mass (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (1999998/3144394:ℝ)*(10001/10000:ℝ)^n ≤
      ∫ ω, ((row (fun i => C i ω) n).sum:ℝ) ∂μ :=
  Pascal199Growth.mass_growth μ p C controls hp hp' hm hi h n

/-- The expected arithmetic mean of the entries in the first N rows tends to infinity. -/
theorem expected_mean_diverges (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => ∫ ω, mean (fun i => C i ω) N ∂μ) atTop atTop :=
  Pascal199Growth.diverges μ p C controls hp hp' hm hi h

#print axioms expected_row_mass
#print axioms expected_mean_diverges
end RandomizedPascal199

namespace RandomizedPascal199
open MeasureTheory Pascal199Stationarity

theorem mean_zero_of_local_balance (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (μ : Measure Quad) (coord : ∀ i, Integrable (fun x : Quad => (x i:ℝ)) μ)
    (spaceE : ∫ x, right energy x ∂μ = ∫ x, left energy x ∂μ)
    (spaceF : ∫ x, right flux x ∂μ = ∫ x, left flux x ∂μ)
    (timeE : ∫ x, update p energy x ∂μ = ∫ x, left energy x ∂μ) :
    ∫ x : Quad, (x 0:ℝ) ∂μ = 0 :=
  finite_mean_balance controls p hp hp' μ coord spaceE spaceF timeE

theorem mean_zero_of_stationary_triples (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (μ : Measure Quad) (coord : ∀ i, Integrable (fun x : Quad => (x i:ℝ)) μ)
    (shift : ∀ t : Triple, μ.map back {t} = μ.map front {t})
    (step : ∀ t : Triple, childLaw p μ {t} = μ.map front {t}) :
    ∫ x : Quad, (x 0:ℝ) ∂μ = 0 :=
  zero_of_stationary_atoms controls p hp hp' μ coord shift step

#print axioms mean_zero_of_stationary_triples
#print axioms mean_zero_of_local_balance
end RandomizedPascal199
