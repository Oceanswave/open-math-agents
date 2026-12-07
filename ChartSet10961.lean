import Form10961x31
import Form10961x44
namespace Cofactor10961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2951239008) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10961^2) : False := by
  apply PowerfulCofactorCharts.exclude 10961 2951239008 105 [(-9039,6200),(-7089,8360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10961Form31.verified
  · exact Cofactor10961Form44.verified
end Cofactor10961
