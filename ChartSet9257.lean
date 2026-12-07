import Form9257x59
namespace Cofactor9257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3303119799) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9257^2) : False := by
  apply PowerfulCofactorCharts.exclude 9257 3303119799 97 [(-2295,8968)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9257Form59.verified
end Cofactor9257
