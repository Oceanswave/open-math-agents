import Form7177x11
namespace Cofactor7177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3913895298) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7177^2) : False := by
  apply PowerfulCofactorCharts.exclude 7177 3913895298 85 [(-6935,1848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7177Form11.verified
end Cofactor7177
