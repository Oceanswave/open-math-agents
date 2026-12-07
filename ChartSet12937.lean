import Form12937x56
import Form12937x61
namespace Cofactor12937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2642502756) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12937^2) : False := by
  apply PowerfulCofactorCharts.exclude 12937 2642502756 114 [(-6665,11088),(-5495,11712)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor12937Form56.verified
  · exact Cofactor12937Form61.verified
end Cofactor12937
