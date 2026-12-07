import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve55057a0 : Chart := ⟨55057,12720303,2255372,600160610058160960759,270151556106071451771,1709404335080390977060452,276061661800387835536,124264215722813715223,249836445,196444196126192771861856054106009,-89447141,-70331499111473582879024199184886,368823,28,13⟩
private def box55057a0 := curve55057a0.asBox
private theorem pass55057a0 : window curve55057a0 box55057a0 qs29 0 14=true := by decide +kernel
private theorem no55057a0 {u v:ℤ} : ¬ Parameters curve55057a0 u v := by
  apply misses (b:=box55057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55057a0
private def shape55057o0 : Shape 55057:=primeShape curve55057a0 (by
  constructor
  · change Nat.Prime 55057;norm_num
  · decide +kernel) no55057a0
theorem viaConic55057 : PowerfulEuclid.Cube.Primitive.SquareGoal 55057:=squareGoal (by decide +kernel) (clearNorm 55057 55057 (by norm_num) (by decide) (by decide) [shape55057o0] (by decide +kernel))
private def curve55073a0 : Chart := ⟨55073,12101321,4538324,104900801254379231337,1842664115331422224,362449326545312101107173,-35689636439000088898,-626916206253713223,-119571788,14744815379164016674535737113241,-33839895,4172915807073952193844743022992,368743,23,11⟩
private def box55073a0 := curve55073a0.asBox
private theorem pass55073a0 : window curve55073a0 box55073a0 qs29 0 12=true := by decide +kernel
private theorem no55073a0 {u v:ℤ} : ¬ Parameters curve55073a0 u v := by
  apply misses (b:=box55073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55073a0
private def shape55073o0 : Shape 55073:=primeShape curve55073a0 (by
  constructor
  · change Nat.Prime 55073;norm_num
  · decide +kernel) no55073a0
theorem viaConic55073 : PowerfulEuclid.Cube.Primitive.SquareGoal 55073:=squareGoal (by decide +kernel) (clearNorm 55073 55073 (by norm_num) (by decide) (by decide) [shape55073o0] (by decide +kernel))
private def curve55201a0 : Chart := ⟨55201,11234249,6480540,1986957068782995,615396567946561,4924415332222931936,867645551726744,268725531676323,-95242,-204803343503429430223923,1505201,3236704368290307656312122,368101,56,7⟩
private def box55201a0 := curve55201a0.asBox
private theorem pass55201a0 : window curve55201a0 box55201a0 qs29 0 8=true := by decide +kernel
private theorem no55201a0 {u v:ℤ} : ¬ Parameters curve55201a0 u v := by
  apply misses (b:=box55201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55201a0
private def shape55201o0 : Shape 55201:=primeShape curve55201a0 (by
  constructor
  · change Nat.Prime 55201;norm_num
  · decide +kernel) no55201a0
theorem viaConic55201 : PowerfulEuclid.Cube.Primitive.SquareGoal 55201:=squareGoal (by decide +kernel) (clearNorm 55201 55201 (by norm_num) (by decide) (by decide) [shape55201o0] (by decide +kernel))
private def curve55217a0 : Chart := ⟨55217,7851872,10329577,2292897980410389,96598244450824,6052373247205961036,524237188106795,22085758930229,-427517,-591591854357649517063472,-501302,-693694472437817486095179,368021,22,17⟩
private def box55217a0 := curve55217a0.asBox
private theorem pass55217a0 : window curve55217a0 box55217a0 qs29 0 18=true := by decide +kernel
private theorem no55217a0 {u v:ℤ} : ¬ Parameters curve55217a0 u v := by
  apply misses (b:=box55217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55217a0
private def shape55217o0 : Shape 55217:=primeShape curve55217a0 (by
  constructor
  · change Nat.Prime 55217;norm_num
  · decide +kernel) no55217a0
theorem viaConic55217 : PowerfulEuclid.Cube.Primitive.SquareGoal 55217:=squareGoal (by decide +kernel) (clearNorm 55217 55217 (by norm_num) (by decide) (by decide) [shape55217o0] (by decide +kernel))
private def curve55249a0 : Chart := ⟨55249,8269425,10013068,9784905525,963026608,24400265062035,-2416946272,-237874915,-170,1024598757704873,5553,-33468217067853881,367862,120,3⟩
private def box55249a0 := curve55249a0.asBox
private theorem pass55249a0 : window curve55249a0 box55249a0 qs29 0 4=true := by decide +kernel
private theorem no55249a0 {u v:ℤ} : ¬ Parameters curve55249a0 u v := by
  apply misses (b:=box55249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55249a0
private def shape55249o0 : Shape 55249:=primeShape curve55249a0 (by
  constructor
  · change Nat.Prime 55249;norm_num
  · decide +kernel) no55249a0
theorem viaConic55249 : PowerfulEuclid.Cube.Primitive.SquareGoal 55249:=squareGoal (by decide +kernel) (clearNorm 55249 55249 (by norm_num) (by decide) (by decide) [shape55249o0] (by decide +kernel))
private def curve55313a0 : Chart := ⟨55313,11933561,5178976,73762220279838813665,635676200198586209,253847200170051404211592,-14605692203384574174,-125870545733224381,54047915,-2716686258578966644971030809808,-146677733,7372668893529280990154137303091,367542,18,15⟩
private def box55313a0 := curve55313a0.asBox
private theorem pass55313a0 : window curve55313a0 box55313a0 qs29 0 16=true := by decide +kernel
private theorem no55313a0 {u v:ℤ} : ¬ Parameters curve55313a0 u v := by
  apply misses (b:=box55313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55313a0
private def shape55313o0 : Shape 55313:=primeShape curve55313a0 (by
  constructor
  · change Nat.Prime 55313;norm_num
  · decide +kernel) no55313a0
theorem viaConic55313 : PowerfulEuclid.Cube.Primitive.SquareGoal 55313:=squareGoal (by decide +kernel) (clearNorm 55313 55313 (by norm_num) (by decide) (by decide) [shape55313o0] (by decide +kernel))
private def curve55441a0 : Chart := ⟨55441,12428064,3994055,4929455921155,29325429288,17344473131195028,2074960806208,12343982251,-20023,-146184447107743155057,26872,196187807155734608335,366906,27,9⟩
private def box55441a0 := curve55441a0.asBox
private theorem pass55441a0 : window curve55441a0 box55441a0 qs29 0 10=true := by decide +kernel
private theorem no55441a0 {u v:ℤ} : ¬ Parameters curve55441a0 u v := by
  apply misses (b:=box55441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55441a0
private def shape55441o0 : Shape 55441:=primeShape curve55441a0 (by
  constructor
  · change Nat.Prime 55441;norm_num
  · decide +kernel) no55441a0
theorem viaConic55441 : PowerfulEuclid.Cube.Primitive.SquareGoal 55441:=squareGoal (by decide +kernel) (clearNorm 55441 55441 (by norm_num) (by decide) (by decide) [shape55441o0] (by decide +kernel))
private def curve55457a0 : Chart := ⟨55457,8809463,9641068,96221588,8809463,254037129229,-26927467,-2465315,13,-924194821885,-217,15426944334542,366826,31,12⟩
private def box55457a0 := curve55457a0.asBox
private theorem pass55457a0 : window curve55457a0 box55457a0 qs29 0 13=true := by decide +kernel
private theorem no55457a0 {u v:ℤ} : ¬ Parameters curve55457a0 u v := by
  apply misses (b:=box55457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55457a0
private def shape55457o0 : Shape 55457:=primeShape curve55457a0 (by
  constructor
  · change Nat.Prime 55457;norm_num
  · decide +kernel) no55457a0
theorem viaConic55457 : PowerfulEuclid.Cube.Primitive.SquareGoal 55457:=squareGoal (by decide +kernel) (clearNorm 55457 55457 (by norm_num) (by decide) (by decide) [shape55457o0] (by decide +kernel))
private def shape55553o0 : Shape 55553:=badShape 55553 73 2780804 12794969 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve55553a0 : Chart := ⟨55553,12217876,4708249,1565607087387405568798664133655336813399,118002292181681419559668188284058150600,5295070037260302894982944511886776661327126,353156625185330394964563482184553956545,26617975612615476357499379025282149599,-562537773631635647,-671905162873803002868278607617658481360501734008654227343946,44634174308623203,53311854891030613144672825656933263878490002901415956578337,366351,18,15⟩
private def box55553a0 := curve55553a0.asBox
private theorem pass55553a0 : window curve55553a0 box55553a0 qs29 0 16=true := by decide +kernel
private theorem no55553a0 {u v:ℤ} : ¬ Parameters curve55553a0 u v := by
  apply misses (b:=box55553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55553a0
private def curve55553a1 : Chart := ⟨55553,12217876,4708249,25531631520943326703453664786885855600598332084359961451080287,1924359609049103627022198376461493060349643731403943227460200,86351025208066726563103440410617304584317010707853869358228731638,10639620167489147468994435831057815927253236952114781792184007,801925066525630985062768709825209152512823173983569719380423,-41734811602299942910659522666,-1501804881162585758553336683576951103711344355208241296074272761120000626040358856873457084199,72206993208534491907117282907,2598330043705642816488825453755716925471486449201172866715890549380015073938329831474404826259,366351,21,13⟩
private def box55553a1 := curve55553a1.asBox
private theorem pass55553a1 : window curve55553a1 box55553a1 qs29 0 14=true := by decide +kernel
private theorem no55553a1 {u v:ℤ} : ¬ Parameters curve55553a1 u v := by
  apply misses (b:=box55553a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55553a1
private def shape55553o1 : Shape 55553:=doubleShape curve55553a0 curve55553a1 73 761 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no55553a0 no55553a1
theorem viaConic55553 : PowerfulEuclid.Cube.Primitive.SquareGoal 55553:=squareGoal (by decide +kernel) (clearNorm 55553 73 (by norm_num) (by decide) (by decide) [shape55553o0,shape55553o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,5,11,3,7,43,3,0,0,3,0,5,3,11,0,3,5,23,3,13,67,3,0,0,3,7,5,3,19,0]
private def accepted : List ℕ:=[55057,55073,55201,55217,55249,55313,55441,55457,55553]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3441+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3441 {b : ℕ} (lo : 55057≤b) (hi : b<55569) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3441,by omega⟩
  have eq : 16*(3441+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic55057
  · exact viaConic55073
  · exact viaConic55201
  · exact viaConic55217
  · exact viaConic55249
  · exact viaConic55313
  · exact viaConic55441
  · exact viaConic55457
  · exact viaConic55553
#print axioms conicRange3441
end PrimeQuartic191889.AllSmall
