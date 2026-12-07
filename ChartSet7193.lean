import Form7193x52
namespace Cofactor7193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3908089138) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7193^2) : False := by
  apply PowerfulCofactorCharts.exclude 7193 3908089138 85 [(-1785,6968)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7193Form52.verified
end Cofactor7193
