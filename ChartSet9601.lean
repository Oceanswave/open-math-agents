import Form9601x24
namespace Cofactor9601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3223741336) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9601^2) : False := by
  apply PowerfulCofactorCharts.exclude 9601 3223741336 98 [(-8449,4560)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9601Form24.verified
end Cofactor9601
