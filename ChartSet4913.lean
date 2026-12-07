import Form4913x47
namespace Cofactor4913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5038949334) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4913^2) : False := by
  apply PowerfulCofactorCharts.exclude 4913 5038949334 71 [(-495,4888)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4913Form47.verified
end Cofactor4913
