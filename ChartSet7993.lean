import Form7993x53
namespace Cofactor7993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3642766151) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7993^2) : False := by
  apply PowerfulCofactorCharts.exclude 7993 3642766151 90 [(-2375,7632)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7993Form53.verified
end Cofactor7993
