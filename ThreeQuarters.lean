import WindowFaces
import BoxCheck0
import BoxGlue0
import BoxGlue25
import BoxGlue28
import BoxGlue9
namespace MinkowskiProjective.Bounds.Eight
open Set OMA.S_oeis_a048820
theorem uniform64 {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) : (Scale.cells f 8 n j).card≤64 :=
  from_faces leaf0 joint0 leaf3 joint622 joint1636 joint1831 hf n j
theorem fixed_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : dimH {x∈Icc (0:ℝ) 1 | f x=x} ≤ ENNReal.ofReal (3/4:ℝ) := dim_three_quarters (uniform64 hf)
#print axioms uniform64
#print axioms fixed_dimension
end MinkowskiProjective.Bounds.Eight
