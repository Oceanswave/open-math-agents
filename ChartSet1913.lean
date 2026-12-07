import Form1913x8
namespace Cofactor1913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9449913961) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1913^2) : False := by
  apply PowerfulCofactorCharts.exclude 1913 9449913961 44 [(-1785,688)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1913Form8.verified
end Cofactor1913
