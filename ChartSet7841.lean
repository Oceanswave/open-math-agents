import Form7841x40
namespace Cofactor7841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3689692713) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7841^2) : False := by
  apply PowerfulCofactorCharts.exclude 7841 3689692713 89 [(-4641,6320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7841Form40.verified
end Cofactor7841
