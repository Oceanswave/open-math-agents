import Form16937x59
namespace Cofactor16937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2208073417) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16937^2) : False := by
  apply PowerfulCofactorCharts.exclude 16937 2208073417 131 [(-9975,13688)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16937Form59.verified
end Cofactor16937
