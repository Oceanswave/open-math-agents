import Form9769x45
namespace Cofactor9769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3186674912) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9769^2) : False := by
  apply PowerfulCofactorCharts.exclude 9769 3186674912 99 [(-5719,7920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9769Form45.verified
end Cofactor9769
