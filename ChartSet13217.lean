import Form13217x49
namespace Cofactor13217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2605049066) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13217^2) : False := by
  apply PowerfulCofactorCharts.exclude 13217 2605049066 115 [(-8415,10192)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13217Form49.verified
end Cofactor13217
