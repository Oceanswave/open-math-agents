import LinearChartForms
import Form42089x8
namespace Cofactor42089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1203535106) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42089^2) : False := by
  apply PowerfulCofactorCharts.exclude 42089 1203535106 206 [(-41961,3280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42089Form8.verified
end Cofactor42089
