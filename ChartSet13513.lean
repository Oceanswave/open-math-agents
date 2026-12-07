import Form13513x43
namespace Cofactor13513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2566866704) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13513^2) : False := by
  apply PowerfulCofactorCharts.exclude 13513 2566866704 117 [(-9815,9288)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13513Form43.verified
end Cofactor13513
