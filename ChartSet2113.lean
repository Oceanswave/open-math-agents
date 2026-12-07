import Form2113x32
namespace Cofactor2113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8843784873) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2113^2) : False := by
  apply PowerfulCofactorCharts.exclude 2113 8843784873 46 [(-65,2112)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2113Form32.verified
end Cofactor2113
