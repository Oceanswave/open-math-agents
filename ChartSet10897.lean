import Form10897x9
import Form10897x41
namespace Cofactor10897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2962783157) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10897^2) : False := by
  apply PowerfulCofactorCharts.exclude 10897 2962783157 105 [(-10735,1872),(-7535,7872)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10897Form9.verified
  · exact Cofactor10897Form41.verified
end Cofactor10897
