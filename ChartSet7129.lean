import Form7129x27
namespace Cofactor7129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3931443976) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7129^2) : False := by
  apply PowerfulCofactorCharts.exclude 7129 3931443976 85 [(-5671,4320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7129Form27.verified
end Cofactor7129
