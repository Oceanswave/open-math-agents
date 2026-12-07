import Form4097x1
import Form4097x31
namespace Cofactor4097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5687575723) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4097^2) : False := by
  apply PowerfulCofactorCharts.exclude 4097 5687575723 65 [(-4095,128),(-2175,3472)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor4097Form1.verified
  · exact Cofactor4097Form31.verified
end Cofactor4097
