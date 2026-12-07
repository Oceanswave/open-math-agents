import Form7753x3
namespace Cofactor7753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3717559930) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7753^2) : False := by
  apply PowerfulCofactorCharts.exclude 7753 3717559930 89 [(-7735,528)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7753Form3.verified
end Cofactor7753
