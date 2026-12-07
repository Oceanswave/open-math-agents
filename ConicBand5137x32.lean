import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve82193a0 : Chart := ⟨82193,18833519,14162236,22103002401268060022759199,4748042145053632132571125,76183054489782920435865355388,-5426186265297479229771949,-1165622688122475196126576,-37029155078,692541192989483222109503884414431545501,25987024091,-486024718315004832652260207867546958264,273087,22,10⟩
private def box82193a0 := curve82193a0.asBox
private theorem pass82193a0 : window curve82193a0 box82193a0 qs29 0 11=true := by decide +kernel
private theorem no82193a0 {u v:ℤ} : ¬ Parameters curve82193a0 u v := by
  apply misses (b:=box82193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82193a0
private def shape82193o0 : Shape 82193:=primeShape curve82193a0 (by
  constructor
  · change Nat.Prime 82193;norm_num
  · decide +kernel) no82193a0
theorem viaConic82193 : PowerfulEuclid.Cube.Primitive.SquareGoal 82193:=squareGoal (by decide +kernel) (clearNorm 82193 82193 (by norm_num) (by decide) (by decide) [shape82193o0] (by decide +kernel))
private def curve82241a0 : Chart := ⟨82241,22767239,6156020,2340,121,10992949,-1141,-59,0,1,1,-5360238,272968,17,8⟩
private def box82241a0 := curve82241a0.asBox
private theorem pass82241a0 : window curve82241a0 box82241a0 qs29 0 9=true := by decide +kernel
private theorem no82241a0 {u v:ℤ} : ¬ Parameters curve82241a0 u v := by
  apply misses (b:=box82241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82241a0
private def shape82241o0 : Shape 82241:=primeShape curve82241a0 (by
  constructor
  · change Nat.Prime 82241;norm_num
  · decide +kernel) no82241a0
theorem viaConic82241 : PowerfulEuclid.Cube.Primitive.SquareGoal 82241:=squareGoal (by decide +kernel) (clearNorm 82241 82241 (by norm_num) (by decide) (by decide) [shape82241o0] (by decide +kernel))
private def curve82337a0 : Chart := ⟨82337,23526857,2163548,100701243291885233414466841906105339012977,51586851834403943108029590515443210319852,391779710775930726585579731259320680620416971,-12998428475936068858363561351823051601332,-6658785750287211561741934563343109421919,3282762949604153368,-166011235128311053662781809759852163821992698683140338198073471,-2907298264862423735,147023767248989280845454263547726878779012109386060917204016563,272729,18,12⟩
private def box82337a0 := curve82337a0.asBox
private theorem pass82337a0 : window curve82337a0 box82337a0 qs29 0 13=true := by decide +kernel
private theorem no82337a0 {u v:ℤ} : ¬ Parameters curve82337a0 u v := by
  apply misses (b:=box82337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82337a0
private def curve82337a1 : Chart := ⟨82337,23526857,2163548,4805257514336231239035298239946078586184167990938717336971007969,2461619135125362998200936927047018695521060557531078766494122189,18694927069706016537935097090069399237419976229594879125162986079488,-1463621275339018064543846993565038329851109030254568921293782915,-749778368214839343436743363441987995249039550506703988617912486,23967213792864980262939004576,-136475084683945326083227542495255170646902327091605055736489691746427815351780491182553640005199,-1203701446953228173271522463441,6854165791938399859738591612620058425886536683346159517911221308022630663879861915345656281990260,272729,20,10⟩
private def box82337a1 := curve82337a1.asBox
private theorem pass82337a1 : window curve82337a1 box82337a1 qs29 0 11=true := by decide +kernel
private theorem no82337a1 {u v:ℤ} : ¬ Parameters curve82337a1 u v := by
  apply misses (b:=box82337a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82337a1
private def shape82337o0 : Shape 82337:=doubleShape curve82337a0 curve82337a1 137 601 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no82337a0 no82337a1
private def shape82337o1 : Shape 82337:=badShape 82337 137 9851767 21474092 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic82337 : PowerfulEuclid.Cube.Primitive.SquareGoal 82337:=squareGoal (by decide +kernel) (clearNorm 82337 137 (by norm_num) (by decide) (by decide) [shape82337o0,shape82337o1] (by decide +kernel))
private def shape82417o0 : Shape 82417:=badShape 82417 73 3597407 23385492 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve82417a0 : Chart := ⟨82417,15857028,17560673,2422012380185195202051145056669735679209174949,351115773349918724877314742828596033076368928,7822869602000519447385072438571866807589391751642,-935632269149112878442446668630745828860837228,-135637311535257590978067043631948356911370067,416211721866284877811,-1257793168008353572735551519964966109350942396136477166699817209018003,-112457650744762535957,339847383833352456923650199767963335336460224401925162532520636346170,272530,20,11⟩
private def box82417a0 := curve82417a0.asBox
private theorem pass82417a0 : window curve82417a0 box82417a0 qs29 0 12=true := by decide +kernel
private theorem no82417a0 {u v:ℤ} : ¬ Parameters curve82417a0 u v := by
  apply misses (b:=box82417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82417a0
private def curve82417a1 : Chart := ⟨82417,15857028,17560673,11174570136420027147872403467009504997944719997102441679889830454309,1619961923977408892211031506734947291071693327147211906011441177504,36092798596239836406169680797639508542063962327460146280558476944236058,3686943220746594584675791814753220839690399104777196746926355690587,534491041763650459967218900074869692558854100091482799494577538061,-17438503831243803033035351522037,-207666002512418471903249022501283742056729094670700512130294293305146212359670855612136189240324644982,44022394058157461620507188681547,524239618464559101256301468277962988669855790811204466213652385246049512013201190105284406879358781869,272530,18,13⟩
private def box82417a1 := curve82417a1.asBox
private theorem pass82417a1 : window curve82417a1 box82417a1 qs29 0 14=true := by decide +kernel
private theorem no82417a1 {u v:ℤ} : ¬ Parameters curve82417a1 u v := by
  apply misses (b:=box82417a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82417a1
private def shape82417o1 : Shape 82417:=doubleShape curve82417a0 curve82417a1 73 1129 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no82417a0 no82417a1
theorem viaConic82417 : PowerfulEuclid.Cube.Primitive.SquareGoal 82417:=squareGoal (by decide +kernel) (clearNorm 82417 73 (by norm_num) (by decide) (by decide) [shape82417o0,shape82417o1] (by decide +kernel))
private def curve82529a0 : Chart := ⟨82529,23705615,389608,14382980012696794695,13233113390537744857,24585731651140083733220,-353406070762574143,-325152548580138090,3710101,-2241269071908778291794407942,-94467632,57067821576302102082617898845,272253,199,3⟩
private def box82529a0 := curve82529a0.asBox
private theorem pass82529a0 : window curve82529a0 box82529a0 qs29 0 4=true := by decide +kernel
private theorem no82529a0 {u v:ℤ} : ¬ Parameters curve82529a0 u v := by
  apply misses (b:=box82529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82529a0
private def shape82529o0 : Shape 82529:=primeShape curve82529a0 (by
  constructor
  · change Nat.Prime 82529;norm_num
  · decide +kernel) no82529a0
theorem viaConic82529 : PowerfulEuclid.Cube.Primitive.SquareGoal 82529:=squareGoal (by decide +kernel) (clearNorm 82529 82529 (by norm_num) (by decide) (by decide) [shape82529o0] (by decide +kernel))
private def curve82561a0 : Chart := ⟨82561,19153241,13996980,206874158956047,2851543637125,896119412027557412,-13991752894468,-192861661117,28775,-1744002481723993461721,664419,-40269274888082502583604,272174,61,2⟩
private def box82561a0 := curve82561a0.asBox
private theorem pass82561a0 : window curve82561a0 box82561a0 qs29 0 3=true := by decide +kernel
private theorem no82561a0 {u v:ℤ} : ¬ Parameters curve82561a0 u v := by
  apply misses (b:=box82561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82561a0
private def shape82561o0 : Shape 82561:=primeShape curve82561a0 (by
  constructor
  · change Nat.Prime 82561;norm_num
  · decide +kernel) no82561a0
theorem viaConic82561 : PowerfulEuclid.Cube.Primitive.SquareGoal 82561:=squareGoal (by decide +kernel) (clearNorm 82561 82561 (by norm_num) (by decide) (by decide) [shape82561o0] (by decide +kernel))
private def curve82609a0 : Chart := ⟨82609,21932225,9095148,139764570759,13058230675,625690430154580,26728534820,2497252139,-2177,-260492965102679031,6654,796196688007912849,272055,21,7⟩
private def box82609a0 := curve82609a0.asBox
private theorem pass82609a0 : window curve82609a0 box82609a0 qs29 0 8=true := by decide +kernel
private theorem no82609a0 {u v:ℤ} : ¬ Parameters curve82609a0 u v := by
  apply misses (b:=box82609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82609a0
private def shape82609o0 : Shape 82609:=primeShape curve82609a0 (by
  constructor
  · change Nat.Prime 82609;norm_num
  · decide +kernel) no82609a0
theorem viaConic82609 : PowerfulEuclid.Cube.Primitive.SquareGoal 82609:=squareGoal (by decide +kernel) (clearNorm 82609 82609 (by norm_num) (by decide) (by decide) [shape82609o0] (by decide +kernel))
private def curve82657a0 : Chart := ⟨82657,12409903,20266272,184152655106243,2324643571107,635160221312556016,66153782745320,835089592787,-82630,-18853749906684109615489,-130189,-29705323086061933277634,271937,23,9⟩
private def box82657a0 := curve82657a0.asBox
private theorem pass82657a0 : window curve82657a0 box82657a0 qs29 0 10=true := by decide +kernel
private theorem no82657a0 {u v:ℤ} : ¬ Parameters curve82657a0 u v := by
  apply misses (b:=box82657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82657a0
private def shape82657o0 : Shape 82657:=primeShape curve82657a0 (by
  constructor
  · change Nat.Prime 82657;norm_num
  · decide +kernel) no82657a0
theorem viaConic82657 : PowerfulEuclid.Cube.Primitive.SquareGoal 82657:=squareGoal (by decide +kernel) (clearNorm 82657 82657 (by norm_num) (by decide) (by decide) [shape82657o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,5,0,3,29,19,3,191,0,3,7,5,3,0,13,3,5,7,3,109,0,3,0,11,3,0,5,3,0,47,3]
private def accepted : List ℕ:=[82193,82241,82337,82417,82529,82561,82609,82657]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5137+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5137 {b : ℕ} (lo : 82193≤b) (hi : b<82705) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5137,by omega⟩
  have eq : 16*(5137+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic82193
  · exact viaConic82241
  · exact viaConic82337
  · exact viaConic82417
  · exact viaConic82529
  · exact viaConic82561
  · exact viaConic82609
  · exact viaConic82657
#print axioms conicRange5137
end PrimeQuartic191889.AllSmall
