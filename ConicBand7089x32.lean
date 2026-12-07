import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve113441a0 : Chart := ⟨113441,37152335,8919664,1386837552781165813790281243132031090438223,922429077100549514243264105378789663390135,4125849667104829667923231050659151457765979180,-599651864573396539606511348039907566671922,-398847229735596351725947810253927095767603,4192963857619015906,-7480112229909151940673450311232012627363285862147556320736185745,11960266221736733585,-21336729024176392061411354122914033711864983691908856165814940321,214462,32,7⟩
private def box113441a0 := curve113441a0.asBox
private theorem pass113441a0 : window curve113441a0 box113441a0 qs29 0 8=true := by decide +kernel
private theorem no113441a0 {u v:ℤ} : ¬ Parameters curve113441a0 u v := by
  apply misses (b:=box113441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113441a0
private def curve113441a1 : Chart := ⟨113441,37152335,8919664,797609954297228933175850783365191716608985651917026533068,530515348521677231788750812170649057509154280066827280135,2372894236854802789591533798101702429846426811531506056500425,338480750959527587207244744795158444265605921539050884345,225134143067949264649786183637922761496827287195135206332,-89767359461191819336944890,-90394132749050529740232850613471663808792355039173230156918137703042667869394499941433,317029203120255458882818483,319242763117782329230404761749025582109366758397189796020641967543940600060742117365126,214462,38,6⟩
private def box113441a1 := curve113441a1.asBox
private theorem pass113441a1 : window curve113441a1 box113441a1 qs29 0 7=true := by decide +kernel
private theorem no113441a1 {u v:ℤ} : ¬ Parameters curve113441a1 u v := by
  apply misses (b:=box113441a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113441a1
private def shape113441o0 : Shape 113441:=doubleShape curve113441a0 curve113441a1 17 6673 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no113441a0 no113441a1
private def curve113441a2 : Chart := ⟨113441,36064600,12617489,732355885949017880484293121595388731302223,57809333986278550234855253757023200499094,4260771605976558283799646044462791118540750842,-19082584801108060226340128959710396940183,-1506305253024938928962124490732150229687,211932589598337606,-23528867519329352102623744587547852006029125729840644217826977,12990341194425971495,-1442194508988969557910246095393089449193879452209573819019174369,214462,12,7⟩
private def box113441a2 := curve113441a2.asBox
private theorem pass113441a2 : window curve113441a2 box113441a2 qs29 0 8=true := by decide +kernel
private theorem no113441a2 {u v:ℤ} : ¬ Parameters curve113441a2 u v := by
  apply misses (b:=box113441a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113441a2
private def curve113441a3 : Chart := ⟨113441,36064600,12617489,357370578136971185904922551289918628904056744718670471282,28209447503362767248417080537599712955289385119891724425,2079145456268351554873460676866652616285490613441710532947410,-130005878406302862311765064573015285780237773063406931257,-10262159859801171341942463041946045296188302942802461632,89302286268029090814731031,-67544757429687441878003102326118718652907569463433506734527480274054913846554418247940,-291135482457955869827270929,220203494933788258232879434919759074137408290870510214583282668866577111406996423889589,214462,19,4⟩
private def box113441a3 := curve113441a3.asBox
private theorem pass113441a3 : window curve113441a3 box113441a3 qs29 0 5=true := by decide +kernel
private theorem no113441a3 {u v:ℤ} : ¬ Parameters curve113441a3 u v := by
  apply misses (b:=box113441a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113441a3
private def shape113441o1 : Shape 113441:=doubleShape curve113441a2 curve113441a3 17 6673 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no113441a2 no113441a3
theorem viaConic113441 : PowerfulEuclid.Cube.Primitive.SquareGoal 113441:=squareGoal (by decide +kernel) (clearNorm 113441 17 (by norm_num) (by decide) (by decide) [shape113441o0,shape113441o1] (by decide +kernel))
private def curve113489a0 : Chart := ⟨113489,34821488,15785255,1606893831,11069296,9452355162220,-96621979,-665593,347,-197223313572260,317,-180172306635177,214394,11,8⟩
private def box113489a0 := curve113489a0.asBox
private theorem pass113489a0 : window curve113489a0 box113489a0 qs29 0 9=true := by decide +kernel
private theorem no113489a0 {u v:ℤ} : ¬ Parameters curve113489a0 u v := by
  apply misses (b:=box113489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113489a0
private def shape113489o0 : Shape 113489:=primeShape curve113489a0 (by
  constructor
  · change Nat.Prime 113489;norm_num
  · decide +kernel) no113489a0
theorem viaConic113489 : PowerfulEuclid.Cube.Primitive.SquareGoal 113489:=squareGoal (by decide +kernel) (clearNorm 113489 113489 (by norm_num) (by decide) (by decide) [shape113489o0] (by decide +kernel))
private def curve113537a0 : Chart := ⟨113537,38145247,2916488,328948,236927,1237623223,77757,56005,1,292550400,-8,-2340403199,214326,21,9⟩
private def box113537a0 := curve113537a0.asBox
private theorem pass113537a0 : window curve113537a0 box113537a0 qs29 0 10=true := by decide +kernel
private theorem no113537a0 {u v:ℤ} : ¬ Parameters curve113537a0 u v := by
  apply misses (b:=box113537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113537a0
private def shape113537o0 : Shape 113537:=primeShape curve113537a0 (by
  constructor
  · change Nat.Prime 113537;norm_num
  · decide +kernel) no113537a0
theorem viaConic113537 : PowerfulEuclid.Cube.Primitive.SquareGoal 113537:=squareGoal (by decide +kernel) (clearNorm 113537 113537 (by norm_num) (by decide) (by decide) [shape113537o0] (by decide +kernel))
private def shape113713o0 : Shape 113713:=badShape 113713 17 4086756 38127169 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape113713o1 : Shape 113713:=badShape 113713 17 7907391 37521404 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic113713 : PowerfulEuclid.Cube.Primitive.SquareGoal 113713:=squareGoal (by decide +kernel) (clearNorm 113713 17 (by norm_num) (by decide) (by decide) [shape113713o0,shape113713o1] (by decide +kernel))
private def curve113761a0 : Chart := ⟨113761,37200816,9399185,305,16,1832852,19,1,0,1,1,114171,214009,43,2⟩
private def box113761a0 := curve113761a0.asBox
private theorem pass113761a0 : window curve113761a0 box113761a0 qs29 0 3=true := by decide +kernel
private theorem no113761a0 {u v:ℤ} : ¬ Parameters curve113761a0 u v := by
  apply misses (b:=box113761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113761a0
private def shape113761o0 : Shape 113761:=primeShape curve113761a0 (by
  constructor
  · change Nat.Prime 113761;norm_num
  · decide +kernel) no113761a0
theorem viaConic113761 : PowerfulEuclid.Cube.Primitive.SquareGoal 113761:=squareGoal (by decide +kernel) (clearNorm 113761 113761 (by norm_num) (by decide) (by decide) [shape113761o0] (by decide +kernel))
private def curve113777a0 : Chart := ⟨113777,27977092,26270687,68413287013261,11307243935936,294486296471332186,21084785541351,3484861258117,42917,3895140945809776160544,64720,5873978190759109749293,213987,21,6⟩
private def box113777a0 := curve113777a0.asBox
private theorem pass113777a0 : window curve113777a0 box113777a0 qs29 0 7=true := by decide +kernel
private theorem no113777a0 {u v:ℤ} : ¬ Parameters curve113777a0 u v := by
  apply misses (b:=box113777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113777a0
private def shape113777o0 : Shape 113777:=primeShape curve113777a0 (by
  constructor
  · change Nat.Prime 113777;norm_num
  · decide +kernel) no113777a0
theorem viaConic113777 : PowerfulEuclid.Cube.Primitive.SquareGoal 113777:=squareGoal (by decide +kernel) (clearNorm 113777 113777 (by norm_num) (by decide) (by decide) [shape113777o0] (by decide +kernel))
private def curve113809a0 : Chart := ⟨113809,38244320,3388473,214784800910854,7815230377405,1323100483598073690,-75244208518561,-2737860508026,-180559,83691528886475877738776,24646,-11423753016665380749505,213941,9,8⟩
private def box113809a0 := curve113809a0.asBox
private theorem pass113809a0 : window curve113809a0 box113809a0 qs29 0 9=true := by decide +kernel
private theorem no113809a0 {u v:ℤ} : ¬ Parameters curve113809a0 u v := by
  apply misses (b:=box113809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113809a0
private def shape113809o0 : Shape 113809:=primeShape curve113809a0 (by
  constructor
  · change Nat.Prime 113809;norm_num
  · decide +kernel) no113809a0
theorem viaConic113809 : PowerfulEuclid.Cube.Primitive.SquareGoal 113809:=squareGoal (by decide +kernel) (clearNorm 113809 113809 (by norm_num) (by decide) (by decide) [shape113809o0] (by decide +kernel))
private def curve113857a0 : Chart := ⟨113857,10469537,36964368,37167015543266048510433923806599480315507422513,1902893198182440384493138597431898157264276672,95895635822076024613874266244971889216475693433857,-7066859957972117558275168481430566945698628782,-361812202297459281521298890948609335991021231,803604401635310840117,-14652439799025695522977971429484349143829131346283863041726346031149076,934428276178955149429,-17037803719538359404981446509983516258310624082865480216286323423510065,213874,25,7⟩
private def box113857a0 := curve113857a0.asBox
private theorem pass113857a0 : window curve113857a0 box113857a0 qs29 0 8=true := by decide +kernel
private theorem no113857a0 {u v:ℤ} : ¬ Parameters curve113857a0 u v := by
  apply misses (b:=box113857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113857a0
private def curve113857a1 : Chart := ⟨113857,10469537,36964368,9619764476453406814321320934332901808207046307539202211079065475849,492516929938528061198597123779429596759079478341969695744845454656,24820218073588403877972084761067328423929815027998583468304334986144089,4543213183778697681554501115726971171663493791834086450159720585027,232605425507869260826276321892335443222726011325138747725812415737,-24452306463923834897499913535639,-286631621086827514289601545377613513861983435152205431085122554537813686579049354714622351256927028577,-3017781578420002613995670725566,-35374643581564459920686415026385383583545386224368010186283339354045016443068094069693954840177731979,213874,14,13⟩
private def box113857a1 := curve113857a1.asBox
private theorem pass113857a1 : window curve113857a1 box113857a1 qs29 0 14=true := by decide +kernel
private theorem no113857a1 {u v:ℤ} : ¬ Parameters curve113857a1 u v := by
  apply misses (b:=box113857a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113857a1
private def shape113857o0 : Shape 113857:=doubleShape curve113857a0 curve113857a1 41 2777 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no113857a0 no113857a1
private def shape113857o1 : Shape 113857:=badShape 113857 41 22660353 31023928 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic113857 : PowerfulEuclid.Cube.Primitive.SquareGoal 113857:=squareGoal (by decide +kernel) (clearNorm 113857 41 (by norm_num) (by decide) (by decide) [shape113857o0,shape113857o1] (by decide +kernel))
private def curve113921a0 : Chart := ⟨113921,38405356,1869415,338682514302433045091635,3778586439873845850756,2097614301084509714166643478,55210643798914789362154,615969768693150911155,-4690002991,-1603720907677488241338340904361586979,-4449578288,-1521508993599148044772405935122270783,213784,11,6⟩
private def box113921a0 := curve113921a0.asBox
private theorem pass113921a0 : window curve113921a0 box113921a0 qs29 0 7=true := by decide +kernel
private theorem no113921a0 {u v:ℤ} : ¬ Parameters curve113921a0 u v := by
  apply misses (b:=box113921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113921a0
private def shape113921o0 : Shape 113921:=primeShape curve113921a0 (by
  constructor
  · change Nat.Prime 113921;norm_num
  · decide +kernel) no113921a0
theorem viaConic113921 : PowerfulEuclid.Cube.Primitive.SquareGoal 113921:=squareGoal (by decide +kernel) (clearNorm 113921 113921 (by norm_num) (by decide) (by decide) [shape113921o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,53,0,3,61,0,3,337,5,3,7,13,3,5,79,3,0,7,3,0,0,3,0,5,3,0,23,3,5,0]
private def accepted : List ℕ:=[113441,113489,113537,113713,113761,113777,113809,113857,113921]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7089+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7089 {b : ℕ} (lo : 113425≤b) (hi : b<113937) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7089,by omega⟩
  have eq : 16*(7089+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic113441
  · exact viaConic113489
  · exact viaConic113537
  · exact viaConic113713
  · exact viaConic113761
  · exact viaConic113777
  · exact viaConic113809
  · exact viaConic113857
  · exact viaConic113921
#print axioms conicRange7089
end PrimeQuartic191889.AllSmall
