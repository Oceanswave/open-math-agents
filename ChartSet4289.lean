import Form4289x8
namespace Cofactor4289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5516544641) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4289^2) : False := by
  apply PowerfulCofactorCharts.exclude 4289 5516544641 66 [(-4161,1040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4289Form8.verified
end Cofactor4289
