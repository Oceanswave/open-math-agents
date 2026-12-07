import Form7817x61
namespace Cofactor7817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3697240994) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7817^2) : False := by
  apply PowerfulCofactorCharts.exclude 7817 3697240994 89 [(-375,7808)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7817Form61.verified
end Cofactor7817
