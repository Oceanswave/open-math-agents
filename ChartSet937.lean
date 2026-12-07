import Form937x19
namespace Cofactor937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 15208210224) (cop : x.Coprime y) (eq : x^4+y^4=b^3*937^2) : False := by
  apply PowerfulCofactorCharts.exclude 937 15208210224 31 [(-215,912)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor937Form19.verified
end Cofactor937
