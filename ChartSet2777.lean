import Form2777x29
namespace Cofactor2777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7370901053) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2777^2) : False := by
  apply PowerfulCofactorCharts.exclude 2777 7370901053 53 [(-1095,2552)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2777Form29.verified
end Cofactor2777
