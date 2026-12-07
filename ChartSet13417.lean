import Form13417x51
namespace Cofactor13417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2579096277) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13417^2) : False := by
  apply PowerfulCofactorCharts.exclude 13417 2579096277 116 [(-8215,10608)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13417Form51.verified
end Cofactor13417
