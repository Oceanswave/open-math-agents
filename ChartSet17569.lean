import Form17569x87
namespace Cofactor17569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2154797547) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17569^2) : False := by
  apply PowerfulCofactorCharts.exclude 17569 2154797547 133 [(-2431,17400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17569Form87.verified
end Cofactor17569
