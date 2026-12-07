import LinearChartForms
import Form30361x56
import Form30361x69
namespace Cofactor30361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1496329092) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30361^2) : False := by
  apply PowerfulCofactorCharts.exclude 30361 1496329092 175 [(-24089,18480),(-20839,22080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor30361Form56.verified
  · exact Cofactor30361Form69.verified
end Cofactor30361
