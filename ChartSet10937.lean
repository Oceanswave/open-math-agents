import Form10937x11
namespace Cofactor10937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2955554869) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10937^2) : False := by
  apply PowerfulCofactorCharts.exclude 10937 2955554869 105 [(-10695,2288)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10937Form11.verified
end Cofactor10937
