import Form7793x7
namespace Cofactor7793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3704828000) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7793^2) : False := by
  apply PowerfulCofactorCharts.exclude 7793 3704828000 89 [(-7695,1232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7793Form7.verified
end Cofactor7793
