import Form977x4
namespace Cofactor977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 14790225378) (cop : x.Coprime y) (eq : x^4+y^4=b^3*977^2) : False := by
  apply PowerfulCofactorCharts.exclude 977 14790225378 32 [(-945,248)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor977Form4.verified
end Cofactor977
