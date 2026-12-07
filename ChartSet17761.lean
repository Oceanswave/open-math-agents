import Form17761x60
namespace Cofactor17761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2139240235) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17761^2) : False := by
  apply PowerfulCofactorCharts.exclude 17761 2139240235 134 [(-10561,14280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17761Form60.verified
end Cofactor17761
