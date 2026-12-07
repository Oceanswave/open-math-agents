import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve : Chart := ⟨100049,24778105,19685432,4225489242694435576460245,18874809314078394351389,20958488472570151105666479680,-149582437314710707956349,-668168777362668544648,1965970965,-1458614957030027455203380240924153711,-55691475776,41319236648008713051402555093556302979,235650,25,5⟩
private def box := curve.asBox
private theorem accepted : window curve box qs29 0 6=true := by decide +kernel
private theorem no {u v:ℤ} : ¬ Parameters curve u v := by
  apply misses (b:=box) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq accepted
private def shape : Shape 100049 := primeShape curve (by
  constructor
  · change Nat.Prime 100049;norm_num
  · decide +kernel) no
theorem conicValue100049 : PowerfulEuclid.Cube.Primitive.SquareGoal 100049:=by
  apply squareGoal (by decide +kernel)
  exact clearNorm 100049 100049 (by norm_num) (by decide) (by decide) [shape] (by decide +kernel)
#print axioms conicValue100049
end PrimeQuartic191889.AllSmall
