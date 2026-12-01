import PascalFifthGrowth
import PascalWiring_0_0
import PascalWiring_0_1
import PascalWiring_0_2
import PascalWiring_0_3
import PascalWiring_1_0
import PascalWiring_1_1
import PascalWiring_1_2
import PascalWiring_1_3
import PascalWiring_2_0
import PascalWiring_2_1
import PascalWiring_2_2
import PascalWiring_2_3
import PascalWiring_3_0
import PascalWiring_3_1
import PascalWiring_3_2
import PascalWiring_3_3
import PascalWiring_4_0
import PascalWiring_4_1
import PascalWiring_4_2
import PascalWiring_4_3
import PascalWiring_5_0
import PascalWiring_5_1
import PascalWiring_5_2
import PascalWiring_5_3
import PascalWiring_6_0
import PascalWiring_6_1
import PascalWiring_6_2
import PascalWiring_6_3
import PascalWiring_7_0
import PascalWiring_7_1
import PascalWiring_7_2
import PascalWiring_7_3
import PascalWiring_8_0
import PascalWiring_8_1
import PascalWiring_8_2
import PascalWiring_8_3
import PascalWiring_9_0
import PascalWiring_9_1
import PascalWiring_9_2
import PascalWiring_9_3
import PascalWiring_10_0
import PascalWiring_10_1
import PascalWiring_10_2
import PascalWiring_10_3
import PascalWiring_11_0
import PascalWiring_11_1
import PascalWiring_11_2
import PascalWiring_11_3
import PascalWiring_12_0
import PascalWiring_12_1
import PascalWiring_12_2
import PascalWiring_12_3
import PascalWiring_13_0
import PascalWiring_13_1
import PascalWiring_13_2
import PascalWiring_13_3
import PascalWiring_14_0
import PascalWiring_14_1
import PascalWiring_14_2
import PascalWiring_14_3
import PascalWiring_15_0
import PascalWiring_15_1
import PascalWiring_15_2
import PascalWiring_15_3
import PascalWiring_16_0
import PascalWiring_16_1
import PascalWiring_16_2
import PascalWiring_16_3
import PascalWiring_17_0
import PascalWiring_17_1
import PascalWiring_17_2
import PascalWiring_17_3
import PascalWiring_18_0
import PascalWiring_18_1
import PascalWiring_18_2
import PascalWiring_18_3
import PascalWiring_19_0
import PascalWiring_19_1
import PascalWiring_19_2
import PascalWiring_19_3
import PascalWiring_20_0
import PascalWiring_20_1
import PascalWiring_20_2
import PascalWiring_20_3
import PascalWiring_21_0
import PascalWiring_21_1
import PascalWiring_21_2
import PascalWiring_21_3
import PascalWiring_22_0
import PascalWiring_22_1
import PascalWiring_22_2
import PascalWiring_22_3
import PascalWiring_23_0
import PascalWiring_23_1
import PascalWiring_23_2
import PascalWiring_23_3

/-! The expected row mass grows exponentially for every sum bias at least one fifth. -/
namespace RandomizedPascal
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_479618

set_option maxHeartbeats 3000000 in
theorem controls : PascalFifthBias.Controls := by
  intro i k
  fin_cases i
  · fin_cases k
    · exact PascalWiring_0_0.control
    · exact PascalWiring_0_1.control
    · exact PascalWiring_0_2.control
    · exact PascalWiring_0_3.control
  · fin_cases k
    · exact PascalWiring_1_0.control
    · exact PascalWiring_1_1.control
    · exact PascalWiring_1_2.control
    · exact PascalWiring_1_3.control
  · fin_cases k
    · exact PascalWiring_2_0.control
    · exact PascalWiring_2_1.control
    · exact PascalWiring_2_2.control
    · exact PascalWiring_2_3.control
  · fin_cases k
    · exact PascalWiring_3_0.control
    · exact PascalWiring_3_1.control
    · exact PascalWiring_3_2.control
    · exact PascalWiring_3_3.control
  · fin_cases k
    · exact PascalWiring_4_0.control
    · exact PascalWiring_4_1.control
    · exact PascalWiring_4_2.control
    · exact PascalWiring_4_3.control
  · fin_cases k
    · exact PascalWiring_5_0.control
    · exact PascalWiring_5_1.control
    · exact PascalWiring_5_2.control
    · exact PascalWiring_5_3.control
  · fin_cases k
    · exact PascalWiring_6_0.control
    · exact PascalWiring_6_1.control
    · exact PascalWiring_6_2.control
    · exact PascalWiring_6_3.control
  · fin_cases k
    · exact PascalWiring_7_0.control
    · exact PascalWiring_7_1.control
    · exact PascalWiring_7_2.control
    · exact PascalWiring_7_3.control
  · fin_cases k
    · exact PascalWiring_8_0.control
    · exact PascalWiring_8_1.control
    · exact PascalWiring_8_2.control
    · exact PascalWiring_8_3.control
  · fin_cases k
    · exact PascalWiring_9_0.control
    · exact PascalWiring_9_1.control
    · exact PascalWiring_9_2.control
    · exact PascalWiring_9_3.control
  · fin_cases k
    · exact PascalWiring_10_0.control
    · exact PascalWiring_10_1.control
    · exact PascalWiring_10_2.control
    · exact PascalWiring_10_3.control
  · fin_cases k
    · exact PascalWiring_11_0.control
    · exact PascalWiring_11_1.control
    · exact PascalWiring_11_2.control
    · exact PascalWiring_11_3.control
  · fin_cases k
    · exact PascalWiring_12_0.control
    · exact PascalWiring_12_1.control
    · exact PascalWiring_12_2.control
    · exact PascalWiring_12_3.control
  · fin_cases k
    · exact PascalWiring_13_0.control
    · exact PascalWiring_13_1.control
    · exact PascalWiring_13_2.control
    · exact PascalWiring_13_3.control
  · fin_cases k
    · exact PascalWiring_14_0.control
    · exact PascalWiring_14_1.control
    · exact PascalWiring_14_2.control
    · exact PascalWiring_14_3.control
  · fin_cases k
    · exact PascalWiring_15_0.control
    · exact PascalWiring_15_1.control
    · exact PascalWiring_15_2.control
    · exact PascalWiring_15_3.control
  · fin_cases k
    · exact PascalWiring_16_0.control
    · exact PascalWiring_16_1.control
    · exact PascalWiring_16_2.control
    · exact PascalWiring_16_3.control
  · fin_cases k
    · exact PascalWiring_17_0.control
    · exact PascalWiring_17_1.control
    · exact PascalWiring_17_2.control
    · exact PascalWiring_17_3.control
  · fin_cases k
    · exact PascalWiring_18_0.control
    · exact PascalWiring_18_1.control
    · exact PascalWiring_18_2.control
    · exact PascalWiring_18_3.control
  · fin_cases k
    · exact PascalWiring_19_0.control
    · exact PascalWiring_19_1.control
    · exact PascalWiring_19_2.control
    · exact PascalWiring_19_3.control
  · fin_cases k
    · exact PascalWiring_20_0.control
    · exact PascalWiring_20_1.control
    · exact PascalWiring_20_2.control
    · exact PascalWiring_20_3.control
  · fin_cases k
    · exact PascalWiring_21_0.control
    · exact PascalWiring_21_1.control
    · exact PascalWiring_21_2.control
    · exact PascalWiring_21_3.control
  · fin_cases k
    · exact PascalWiring_22_0.control
    · exact PascalWiring_22_1.control
    · exact PascalWiring_22_2.control
    · exact PascalWiring_22_3.control
  · fin_cases k
    · exact PascalWiring_23_0.control
    · exact PascalWiring_23_1.control
    · exact PascalWiring_23_2.control
    · exact PascalWiring_23_3.control

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

/-- An explicit lower bound on the expected sum in every row. -/
theorem expected_row_mass (hp : 1/5 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (2000010/3004850:ℝ)*(10001/10000:ℝ)^n ≤
      ∫ ω, ((row (fun i => C i ω) n).sum:ℝ) ∂μ :=
  PascalFifthGrowth.mass_growth μ p C controls hp hp' hm hi h n

/-- The expected arithmetic mean of the entries in the first N rows tends to infinity. -/
theorem expected_mean_diverges (hp : 1/5 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => ∫ ω, mean (fun i => C i ω) N ∂μ) atTop atTop :=
  PascalFifthGrowth.diverges μ p C controls hp hp' hm hi h

#print axioms expected_row_mass
#print axioms expected_mean_diverges
end RandomizedPascal
