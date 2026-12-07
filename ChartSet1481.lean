import Form1481x16
namespace Cofactor1481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 11208163615) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1481^2) : False := by
  apply PowerfulCofactorCharts.exclude 1481 11208163615 39 [(-969,1120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1481Form16.verified
end Cofactor1481
