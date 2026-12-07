import Form2161x15
namespace Cofactor2161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8712336811) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2161^2) : False := by
  apply PowerfulCofactorCharts.exclude 2161 8712336811 47 [(-1711,1320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2161Form15.verified
end Cofactor2161
