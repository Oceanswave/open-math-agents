import Form4201x40
namespace Cofactor4201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5593316311) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4201^2) : False := by
  apply PowerfulCofactorCharts.exclude 4201 5593316311 65 [(-1001,4080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4201Form40.verified
end Cofactor4201
