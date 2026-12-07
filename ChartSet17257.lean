import Form17257x84
namespace Cofactor17257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2180691856) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17257^2) : False := by
  apply PowerfulCofactorCharts.exclude 17257 2180691856 132 [(-3145,16968)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17257Form84.verified
end Cofactor17257
