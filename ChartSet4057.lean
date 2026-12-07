import Form4057x24
namespace Cofactor4057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5724899001) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4057^2) : False := by
  apply PowerfulCofactorCharts.exclude 4057 5724899001 64 [(-2905,2832)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4057Form24.verified
end Cofactor4057
