import Form7121x55
namespace Cofactor7121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3934387913) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7121^2) : False := by
  apply PowerfulCofactorCharts.exclude 7121 3934387913 85 [(-1071,7040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7121Form55.verified
end Cofactor7121
