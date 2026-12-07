import Form7937x4
namespace Cofactor7937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3659880575) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7937^2) : False := by
  apply PowerfulCofactorCharts.exclude 7937 3659880575 90 [(-7905,712)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7937Form4.verified
end Cofactor7937
