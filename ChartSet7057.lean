import Form7057x1
namespace Cofactor7057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3958139437) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7057^2) : False := by
  apply PowerfulCofactorCharts.exclude 7057 3958139437 85 [(-7055,168)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7057Form1.verified
end Cofactor7057
