import Form13817x19
import Form13817x44
namespace Cofactor13817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2529076674) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13817^2) : False := by
  apply PowerfulCofactorCharts.exclude 13817 2529076674 118 [(-13095,4408),(-9945,9592)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor13817Form19.verified
  · exact Cofactor13817Form44.verified
end Cofactor13817
