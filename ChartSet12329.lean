import Form12329x77
namespace Cofactor12329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2728679947) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12329^2) : False := by
  apply PowerfulCofactorCharts.exclude 12329 2728679947 112 [(-471,12320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12329Form77.verified
end Cofactor12329
