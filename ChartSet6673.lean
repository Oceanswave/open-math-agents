import Form6673x52
namespace Cofactor6673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4108567419) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6673^2) : False := by
  apply PowerfulCofactorCharts.exclude 6673 4108567419 82 [(-1265,6552)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6673Form52.verified
end Cofactor6673
