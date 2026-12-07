import Form17177x4
import Form17177x61
namespace Cofactor17177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2187457500) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17177^2) : False := by
  apply PowerfulCofactorCharts.exclude 17177 2187457500 132 [(-17145,1048),(-9735,14152)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17177Form4.verified
  · exact Cofactor17177Form61.verified
end Cofactor17177
