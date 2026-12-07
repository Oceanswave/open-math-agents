import Form13337x56
namespace Cofactor13337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2589399542) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13337^2) : False := by
  apply PowerfulCofactorCharts.exclude 13337 2589399542 116 [(-7065,11312)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13337Form56.verified
end Cofactor13337
