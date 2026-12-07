import Form9377x56
namespace Cofactor9377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3274878739) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9377^2) : False := by
  apply PowerfulCofactorCharts.exclude 9377 3274878739 97 [(-3105,8848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9377Form56.verified
end Cofactor9377
