import Form13649x68
namespace Cofactor13649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2549787250) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13649^2) : False := by
  apply PowerfulCofactorCharts.exclude 13649 2549787250 117 [(-4401,12920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13649Form68.verified
end Cofactor13649
