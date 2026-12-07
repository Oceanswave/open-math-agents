import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve75041a0 : Chart := ⟨75041,18601711,8748920,9867899682784415812085395,119019284325145784760437,42314721692855402961392419904,-4780950027961701253050913,-57664271933673134052124,18264786968,-374451503353243683075505677033388180131,-52004793141,1066164801557180997486388827729387117704,292384,18,9⟩
private def box75041a0 := curve75041a0.asBox
private theorem pass75041a0 : window curve75041a0 box75041a0 qs29 0 10=true := by decide +kernel
private theorem no75041a0 {u v:ℤ} : ¬ Parameters curve75041a0 u v := by
  apply misses (b:=box75041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75041a0
private def shape75041o0 : Shape 75041:=primeShape curve75041a0 (by
  constructor
  · change Nat.Prime 75041;norm_num
  · decide +kernel) no75041a0
theorem viaConic75041 : PowerfulEuclid.Cube.Primitive.SquareGoal 75041:=squareGoal (by decide +kernel) (clearNorm 75041 75041 (by norm_num) (by decide) (by decide) [shape75041o0] (by decide +kernel))
private def curve75169a0 : Chart := ⟨75169,16985097,11672180,9295533,1129472,34653552135,2151424,261413,-2,-16040927131,55,441125496103,292011,20,11⟩
private def box75169a0 := curve75169a0.asBox
private theorem pass75169a0 : window curve75169a0 box75169a0 qs29 0 12=true := by decide +kernel
private theorem no75169a0 {u v:ℤ} : ¬ Parameters curve75169a0 u v := by
  apply misses (b:=box75169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75169a0
private def shape75169o0 : Shape 75169:=primeShape curve75169a0 (by
  constructor
  · change Nat.Prime 75169;norm_num
  · decide +kernel) no75169a0
theorem viaConic75169 : PowerfulEuclid.Cube.Primitive.SquareGoal 75169:=squareGoal (by decide +kernel) (clearNorm 75169 75169 (by norm_num) (by decide) (by decide) [shape75169o0] (by decide +kernel))
private def curve75217a0 : Chart := ⟨75217,18827783,8429832,233434872,18827783,972207334189,-84638375,-6826542,13,-4582514287218,-334,117735367071601,291871,21,9⟩
private def box75217a0 := curve75217a0.asBox
private theorem pass75217a0 : window curve75217a0 box75217a0 qs29 0 10=true := by decide +kernel
private theorem no75217a0 {u v:ℤ} : ¬ Parameters curve75217a0 u v := by
  apply misses (b:=box75217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75217a0
private def shape75217o0 : Shape 75217:=primeShape curve75217a0 (by
  constructor
  · change Nat.Prime 75217;norm_num
  · decide +kernel) no75217a0
theorem viaConic75217 : PowerfulEuclid.Cube.Primitive.SquareGoal 75217:=squareGoal (by decide +kernel) (clearNorm 75217 75217 (by norm_num) (by decide) (by decide) [shape75217o0] (by decide +kernel))
private def curve75329a0 : Chart := ⟨75329,19773920,6036833,3760128694413,307221372560,16240724938682200,710701824775,58067903477,16011,49148310085604711885,18257,56042764176683856404,291545,15,12⟩
private def box75329a0 := curve75329a0.asBox
private theorem pass75329a0 : window curve75329a0 box75329a0 qs29 0 13=true := by decide +kernel
private theorem no75329a0 {u v:ℤ} : ¬ Parameters curve75329a0 u v := by
  apply misses (b:=box75329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75329a0
private def shape75329o0 : Shape 75329:=primeShape curve75329a0 (by
  constructor
  · change Nat.Prime 75329;norm_num
  · decide +kernel) no75329a0
theorem viaConic75329 : PowerfulEuclid.Cube.Primitive.SquareGoal 75329:=squareGoal (by decide +kernel) (clearNorm 75329 75329 (by norm_num) (by decide) (by decide) [shape75329o0] (by decide +kernel))
private def curve75377a0 : Chart := ⟨75377,18328543,9609028,1161368114621,1643391801,4968336571245488,-343697451083,-486348442,2699,-3968444457568995060,17108,-25154556420930110221,291406,15,12⟩
private def box75377a0 := curve75377a0.asBox
private theorem pass75377a0 : window curve75377a0 box75377a0 qs29 0 13=true := by decide +kernel
private theorem no75377a0 {u v:ℤ} : ¬ Parameters curve75377a0 u v := by
  apply misses (b:=box75377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75377a0
private def shape75377o0 : Shape 75377:=primeShape curve75377a0 (by
  constructor
  · change Nat.Prime 75377;norm_num
  · decide +kernel) no75377a0
theorem viaConic75377 : PowerfulEuclid.Cube.Primitive.SquareGoal 75377:=squareGoal (by decide +kernel) (clearNorm 75377 75377 (by norm_num) (by decide) (by decide) [shape75377o0] (by decide +kernel))
private def shape75409o0 : Shape 75409:=badShape 75409 73 4398823 20235240 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve75409a0 : Chart := ⟨75409,14795352,14488345,2617082880946426274012114121667155479209122257,608583632121135416798862297233328106368525306,7050091797663723654153349375692367734300919384086,482711670855541832839248204260088090057329253,112251096079269101628118612152267765271183667,507262314841298436197,659625890783942807857465470882688445770400568086097913935800097394851,266352610352431632730,346355470781065803179582690668192615531801132056294789301662283930057,291313,17,17⟩
private def box75409a0 := curve75409a0.asBox
private theorem pass75409a0 : window curve75409a0 box75409a0 qs29 0 18=true := by decide +kernel
private theorem no75409a0 {u v:ℤ} : ¬ Parameters curve75409a0 u v := by
  apply misses (b:=box75409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75409a0
private def curve75409a1 : Chart := ⟨75409,14795352,14488345,116548277240710287130311100880337616254467957185545397237402735409,27102456096063773904299162581538936405337182334369291460306087626,313966385775843653160250566798081313712981317233534204412095677042610,-51251705756391047499049731460745562395914556186447848139854691691,-11918212246433562168486712479845654553659476820007289609436236285,1535548713132715752046036254433,-212006520217784559774214387671098173130892569557448368231535325051389240435265902561497285583630495,-4830095131253645310482903181326,666870189359759205971532197964143261722574857122679977892210423479954805053007259767356045821987793,291313,32,9⟩
private def box75409a1 := curve75409a1.asBox
private theorem pass75409a1 : window curve75409a1 box75409a1 qs29 0 10=true := by decide +kernel
private theorem no75409a1 {u v:ℤ} : ¬ Parameters curve75409a1 u v := by
  apply misses (b:=box75409a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75409a1
private def shape75409o1 : Shape 75409:=doubleShape curve75409a0 curve75409a1 73 1033 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no75409a0 no75409a1
theorem viaConic75409 : PowerfulEuclid.Cube.Primitive.SquareGoal 75409:=squareGoal (by decide +kernel) (clearNorm 75409 73 (by norm_num) (by decide) (by decide) [shape75409o0,shape75409o1] (by decide +kernel))
private def curve75521a0 : Chart := ⟨75521,17344231,11397620,110687368355624083543580,6753439413215810897463,441208842428333014735363669,24110559162595301171933,1471073013500453922281,-2553964579,-245452973640773481488448093350188926,-4407622123,-423601785894309794121939067498501081,290989,20,9⟩
private def box75521a0 := curve75521a0.asBox
private theorem pass75521a0 : window curve75521a0 box75521a0 qs29 0 10=true := by decide +kernel
private theorem no75521a0 {u v:ℤ} : ¬ Parameters curve75521a0 u v := by
  apply misses (b:=box75521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass75521a0
private def shape75521o0 : Shape 75521:=primeShape curve75521a0 (by
  constructor
  · change Nat.Prime 75521;norm_num
  · decide +kernel) no75521a0
theorem viaConic75521 : PowerfulEuclid.Cube.Primitive.SquareGoal 75521:=squareGoal (by decide +kernel) (clearNorm 75521 75521 (by norm_num) (by decide) (by decide) [shape75521o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,37,7,3,43,227,3,0,5,3,0,23,3,5,83,3,7,0,3,11,0,3,0,5,3,61,71,3,5,0]
private def accepted : List ℕ:=[75041,75169,75217,75329,75377,75409,75521]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4689+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4689 {b : ℕ} (lo : 75025≤b) (hi : b<75537) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4689,by omega⟩
  have eq : 16*(4689+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic75041
  · exact viaConic75169
  · exact viaConic75217
  · exact viaConic75329
  · exact viaConic75377
  · exact viaConic75409
  · exact viaConic75521
#print axioms conicRange4689
end PrimeQuartic191889.AllSmall
