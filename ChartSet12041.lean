import Form12041x35
namespace Cofactor12041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2772018537) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12041^2) : False := by
  apply PowerfulCofactorCharts.exclude 12041 2772018537 110 [(-9591,7280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12041Form35.verified
end Cofactor12041
