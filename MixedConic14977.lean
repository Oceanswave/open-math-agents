import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def shape14977o0 : Shape 14977:=badShape 14977 17 1031588 1515033 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve14977a0 : Chart := ⟨14977,1178983,1403388,39722050444507058568631174820337442204,9036078229912205372240974165698175371,27505322860462807224748257240282134732879,-13492265280464366306966220111126847971,-3069256576855880884762117925611872560,-22615269606644984,211286490559508076978012913025143842385111923258673973423,130698405730416599,-1221069124923827496478404554073560997825466706067582272289,979173,77,52⟩
private def box14977a0 := curve14977a0.asBox
private theorem pass14977a0 : window curve14977a0 box14977a0 qs29 0 53=true := by decide +kernel
private theorem no14977a0 {u v:ℤ} : ¬ Parameters curve14977a0 u v := by
  apply misses (b:=box14977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14977a0
private def curve14977a1 : Chart := ⟨14977,1178983,1403388,409020349026671788255684685445854183639148870394382593,93045042446476831140413416065960274629811025913036531,283223968421399363033406516790282021895293973822270512064,96874936701071221528453285161817475395382034912320645,22037369580267880393822367995082186099343548638660672,10039705409860931004095951,673468814417952219082172188515247275034535050761218199238015331596378450081299131,-5109154663261755828872651,-342724830388475412129272929333632914757165861489195666665429430118919576194100280,979173,68,57⟩
private def box14977a1 := curve14977a1.asBox
private theorem pass14977a1 : window curve14977a1 box14977a1 qs29 0 58=true := by decide +kernel
private theorem no14977a1 {u v:ℤ} : ¬ Parameters curve14977a1 u v := by
  apply misses (b:=box14977a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤57 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass14977a1
private def shape14977o1 : Shape 14977:=doubleShape curve14977a0 curve14977a1 17 881 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no14977a0 no14977a1
theorem viaConic14977 : PowerfulEuclid.Cube.Primitive.SquareGoal 14977:=squareGoal (by decide +kernel) (clearNorm 14977 17 (by norm_num) (by decide) (by decide) [shape14977o0,shape14977o1] (by decide +kernel))
#print axioms viaConic14977
end PrimeQuartic191889.AllSmall
