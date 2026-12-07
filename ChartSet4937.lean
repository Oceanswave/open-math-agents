import Form4937x29
namespace Cofactor4937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5022605674) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4937^2) : False := by
  apply PowerfulCofactorCharts.exclude 4937 5022605674 71 [(-3255,3712)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4937Form29.verified
end Cofactor4937
