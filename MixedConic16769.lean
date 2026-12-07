import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def shape16769o0 : Shape 16769:=badShape 16769 41 14672 2171455 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape16769o1 : Shape 16769:=badShape 16769 41 1349665 1701128 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic16769 : PowerfulEuclid.Cube.Primitive.SquareGoal 16769:=squareGoal (by decide +kernel) (clearNorm 16769 41 (by norm_num) (by decide) (by decide) [shape16769o0,shape16769o1] (by decide +kernel))
#print axioms viaConic16769
end PrimeQuartic191889.AllSmall
