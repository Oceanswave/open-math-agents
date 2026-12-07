import Form12161x56
namespace Cofactor12161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2753752950) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12161^2) : False := by
  apply PowerfulCofactorCharts.exclude 12161 2753752950 111 [(-5889,10640)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12161Form56.verified
end Cofactor12161
