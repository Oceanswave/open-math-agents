import Form13177x36
namespace Cofactor13177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2610318314) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13177^2) : False := by
  apply PowerfulCofactorCharts.exclude 13177 2610318314 115 [(-10585,7848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13177Form36.verified
end Cofactor13177
