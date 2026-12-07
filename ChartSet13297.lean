import Form13297x79
namespace Cofactor13297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2594589892) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13297^2) : False := by
  apply PowerfulCofactorCharts.exclude 13297 2594589892 116 [(-815,13272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13297Form79.verified
end Cofactor13297
