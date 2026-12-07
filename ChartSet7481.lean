import Form7481x16
namespace Cofactor7481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3807133137) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7481^2) : False := by
  apply PowerfulCofactorCharts.exclude 7481 3807133137 87 [(-6969,2720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7481Form16.verified
end Cofactor7481
