import Form6257x4
namespace Cofactor6257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4288713791) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6257^2) : False := by
  apply PowerfulCofactorCharts.exclude 6257 4288713791 80 [(-6225,632)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6257Form4.verified
end Cofactor6257
