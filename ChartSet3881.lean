import Form3881x20
namespace Cofactor3881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5896696009) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3881^2) : False := by
  apply PowerfulCofactorCharts.exclude 3881 5896696009 63 [(-3081,2360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3881Form20.verified
end Cofactor3881
