import Form10601x20
namespace Cofactor10601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3017680650) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10601^2) : False := by
  apply PowerfulCofactorCharts.exclude 10601 3017680650 103 [(-9801,4040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10601Form20.verified
end Cofactor10601
