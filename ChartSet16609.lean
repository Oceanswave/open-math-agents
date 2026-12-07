import Form16609x15
import Form16609x47
namespace Cofactor16609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2237049072) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16609^2) : False := by
  apply PowerfulCofactorCharts.exclude 16609 2237049072 129 [(-16159,3840),(-12191,11280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor16609Form15.verified
  · exact Cofactor16609Form47.verified
end Cofactor16609
