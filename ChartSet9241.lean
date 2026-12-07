import Form9241x5
namespace Cofactor9241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3306931413) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9241^2) : False := by
  apply PowerfulCofactorCharts.exclude 9241 3306931413 97 [(-9191,960)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9241Form5.verified
end Cofactor9241
