import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve : Chart := ⟨20113,2615481,1138256,3416318019,109744000,5444342586879,392783774,12617579,-72,-45068508837811,11429,7153999826490860,784911,345,3⟩
private def box := curve.asBox
private theorem accepted : window curve box qs29 0 4=true := by decide +kernel
private theorem no {u v:ℤ} : ¬ Parameters curve u v := by
  apply misses (b:=box) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq accepted
private def shape : Shape 20113 := primeShape curve (by
  constructor
  · change Nat.Prime 20113;norm_num
  · decide +kernel) no
theorem conicValue20113 : PowerfulEuclid.Cube.Primitive.SquareGoal 20113:=by
  apply squareGoal (by decide +kernel)
  exact clearNorm 20113 20113 (by norm_num) (by decide) (by decide) [shape] (by decide +kernel)
#print axioms conicValue20113
end PrimeQuartic191889.AllSmall
