import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve142609a0 : Chart := ⟨142609,46763748,26710255,10323365737239,42565402624,70428274680154170,4358378521388,17970508967,-15691,-466553340800480707936,36723,1091915004411194508797,180641,10,6⟩
private def box142609a0 := curve142609a0.asBox
private theorem pass142609a0 : window curve142609a0 box142609a0 qs29 0 7=true := by decide +kernel
private theorem no142609a0 {u v:ℤ} : ¬ Parameters curve142609a0 u v := by
  apply misses (b:=box142609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142609a0
private def shape142609o0 : Shape 142609:=primeShape curve142609a0 (by
  constructor
  · change Nat.Prime 142609;norm_num
  · decide +kernel) no142609a0
theorem viaConic142609 : PowerfulEuclid.Cube.Primitive.SquareGoal 142609:=squareGoal (by decide +kernel) (clearNorm 142609 142609 (by norm_num) (by decide) (by decide) [shape142609o0] (by decide +kernel))
private def curve142657a0 : Chart := ⟨142657,29918548,44811783,917834224303436,17767565067721,4871650221710945838,22623237735123,437943844169,-123747,-14859400549650891185305,243850,29281233678653784055667,180596,11,8⟩
private def box142657a0 := curve142657a0.asBox
private theorem pass142657a0 : window curve142657a0 box142657a0 qs29 0 9=true := by decide +kernel
private theorem no142657a0 {u v:ℤ} : ¬ Parameters curve142657a0 u v := by
  apply misses (b:=box142657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142657a0
private def shape142657o0 : Shape 142657:=primeShape curve142657a0 (by
  constructor
  · change Nat.Prime 142657;norm_num
  · decide +kernel) no142657a0
theorem viaConic142657 : PowerfulEuclid.Cube.Primitive.SquareGoal 142657:=squareGoal (by decide +kernel) (clearNorm 142657 142657 (by norm_num) (by decide) (by decide) [shape142657o0] (by decide +kernel))
private def curve142673a0 : Chart := ⟨142673,23794144,48353191,49576744,2095875,219839859572,7678325,324604,12,408579124861,-167,-5686059487649,180580,37,2⟩
private def box142673a0 := curve142673a0.asBox
private theorem pass142673a0 : window curve142673a0 box142673a0 qs29 0 3=true := by decide +kernel
private theorem no142673a0 {u v:ℤ} : ¬ Parameters curve142673a0 u v := by
  apply misses (b:=box142673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142673a0
private def shape142673o0 : Shape 142673:=primeShape curve142673a0 (by
  constructor
  · change Nat.Prime 142673;norm_num
  · decide +kernel) no142673a0
theorem viaConic142673 : PowerfulEuclid.Cube.Primitive.SquareGoal 142673:=squareGoal (by decide +kernel) (clearNorm 142673 142673 (by norm_num) (by decide) (by decide) [shape142673o0] (by decide +kernel))
private def curve142897a0 : Chart := ⟨142897,51441688,16481673,23299572255236925974391143,2263693529158615850812668,161009194755490252392457621636,-10871331215405801327573376,-1056215189535201113568169,19974928164,-1500619838317732229604015689556061279393,51999511273,-3906472031259834393519545984743160794642,180368,11,6⟩
private def box142897a0 := curve142897a0.asBox
private theorem pass142897a0 : window curve142897a0 box142897a0 qs29 0 7=true := by decide +kernel
private theorem no142897a0 {u v:ℤ} : ¬ Parameters curve142897a0 u v := by
  apply misses (b:=box142897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142897a0
private def shape142897o0 : Shape 142897:=primeShape curve142897a0 (by
  constructor
  · change Nat.Prime 142897;norm_num
  · decide +kernel) no142897a0
theorem viaConic142897 : PowerfulEuclid.Cube.Primitive.SquareGoal 142897:=squareGoal (by decide +kernel) (clearNorm 142897 142897 (by norm_num) (by decide) (by decide) [shape142897o0] (by decide +kernel))
private def curve142913a0 : Chart := ⟨142913,52780156,11538119,1706018381129735724171363037319475915016056369767,932871701908213047667206652323381054709217245950,8423711729246506073568200984962881862888112616758372,668988961110098481715956366782756267746551751186,365811340376833913483794417270608116046710802203,-4036346699011673646350,-13332979285758757679965313028041982416933763232151040598677543309160513307,17660031662467890242057,58335136671778549187516774418692701783964206734874460659614094902421876150,180353,20,5⟩
private def box142913a0 := curve142913a0.asBox
private theorem pass142913a0 : window curve142913a0 box142913a0 qs29 0 6=true := by decide +kernel
private theorem no142913a0 {u v:ℤ} : ¬ Parameters curve142913a0 u v := by
  apply misses (b:=box142913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142913a0
private def curve142913a1 : Chart := ⟨142913,52780156,11538119,39834081801609417830645018745244839243186200551953674991003789571653582563,21781762784765964462665260191429885183111881241789771206909541484193207500,196686522142732282347909409921861543588342093499020648358733577544575823436358,-11773908452288554248411868394243660607930190479928590759475640361317873342,-6438117043454448237158430343066905979595376677017280313582470291110963373,22850585332265042586590581629126162,-1328427245261254925839976110799066903946707825121493767941243756491177695100054118245843232464840679704505056177,1046195974935805528659741318931909,-60820990656418467690243118983770201460399062424431042764505800772499470135119290982077407477216259401308894666,180353,28,4⟩
private def box142913a1 := curve142913a1.asBox
private theorem pass142913a1 : window curve142913a1 box142913a1 qs29 0 5=true := by decide +kernel
private theorem no142913a1 {u v:ℤ} : ¬ Parameters curve142913a1 u v := by
  apply misses (b:=box142913a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142913a1
private def shape142913o0 : Shape 142913:=doubleShape curve142913a0 curve142913a1 241 593 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no142913a0 no142913a1
private def shape142913o1 : Shape 142913:=badShape 142913 241 11916884 52695929 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic142913 : PowerfulEuclid.Cube.Primitive.SquareGoal 142913:=squareGoal (by decide +kernel) (clearNorm 142913 241 (by norm_num) (by decide) (by decide) [shape142913o0,shape142913o1] (by decide +kernel))
private def curve142993a0 : Chart := ⟨142993,34687161,41479856,1383056686046889,4909823098000,8110919228752359459,-36490864331254,-129541825991,-154121,32981929922664764944528,-500048,107010388551648836829383,180277,15,5⟩
private def box142993a0 := curve142993a0.asBox
private theorem pass142993a0 : window curve142993a0 box142993a0 qs29 0 6=true := by decide +kernel
private theorem no142993a0 {u v:ℤ} : ¬ Parameters curve142993a0 u v := by
  apply misses (b:=box142993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142993a0
private def shape142993o0 : Shape 142993:=primeShape curve142993a0 (by
  constructor
  · change Nat.Prime 142993;norm_num
  · decide +kernel) no142993a0
theorem viaConic142993 : PowerfulEuclid.Cube.Primitive.SquareGoal 142993:=squareGoal (by decide +kernel) (clearNorm 142993 142993 (by norm_num) (by decide) (by decide) [shape142993o0] (by decide +kernel))
private def curve143041a0 : Chart := ⟨143041,53824600,5443839,1009089671560947484859544151541146915805380973041,88371433471496279622937289068074791695659287750,7308645139930739730545655697308682954374755774896590,-25613157045741518991843019708930064930660800808,-2243082520467580268376700548677254784834057439,4786171603523449081265,-887888626737110661479585655531866777035245102370667302481519918918980873,-13097311912599025728763,2429698567319280843582446335520136493109321537708536830337928620349688340,180232,11,4⟩
private def box143041a0 := curve143041a0.asBox
private theorem pass143041a0 : window curve143041a0 box143041a0 qs29 0 5=true := by decide +kernel
private theorem no143041a0 {u v:ℤ} : ¬ Parameters curve143041a0 u v := by
  apply misses (b:=box143041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143041a0
private def curve143041a1 : Chart := ⟨143041,53824600,5443839,95717639459664495614389417437760639939453740566228364600414441234351289873,8382510738093026955238411008830061483550288511285780168643707565995815750,693264711906494795494588267959655100710456944517907166429059724882716519890770,-31433762182347063881970057364720173379421172571392843789993944116183875934,-2752824354211360624213951533311454589790831344835223668143566150369394563,26031202437064326222182886690683329,-5926492069020294501946333636287262040371843400234819795198410557093250927864358759098007297519333963692379629345,-241325319162992352550001657048809138,54942240702521998756335575804713157479957478265009690065496649944853983382057945123544722579895523237701197014321,180232,22,2⟩
private def box143041a1 := curve143041a1.asBox
private theorem pass143041a1 : window curve143041a1 box143041a1 qs29 0 3=true := by decide +kernel
private theorem no143041a1 {u v:ℤ} : ¬ Parameters curve143041a1 u v := by
  apply misses (b:=box143041a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143041a1
private def shape143041o0 : Shape 143041:=doubleShape curve143041a0 curve143041a1 313 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no143041a0 no143041a1
private def curve143041a2 : Chart := ⟨143041,50990175,18075536,2991353956094055042823993686257120266487257835927,1452048545733722065111922397233238658214545388775,13846831828287740526392726805909245313519630060024360,-1043165669045542215735570504194162122189123930707,-506368425445303029228310566642129308196163956412,-4974244445452061501915,24019448005449791684157689590661536822115825280971025911996147079457197973,15642825039513040510523,-75535496257821095037734325755867849577323213094256128937003811631168340872,180232,33,3⟩
private def box143041a2 := curve143041a2.asBox
private theorem pass143041a2 : window curve143041a2 box143041a2 qs29 0 4=true := by decide +kernel
private theorem no143041a2 {u v:ℤ} : ¬ Parameters curve143041a2 u v := by
  apply misses (b:=box143041a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143041a2
private def curve143041a3 : Chart := ⟨143041,50990175,18075536,244030495792447665818150169580445833483422920231117780518977996972163874992,118456101060265641344659752647058423289422195440393429522388247019763557775,1129605284365571351481689678627496284392838771351740032663833145980097318641985,52192487342375574764760005597426705928716576539711428513190566333602754849,25335024358895782556503126285118501073062669595393405227899294463276559253,-23139713900717495228192337328248689,-5590473493946717765484505785889245224294011839413125687257416819518869434386761533251258448467541912083389715355,-163949302160104022906789912694903682,-39609574777357261028337526586221820358122654148945687795896628075974832692892319909457005810597076186258357132199,180232,67,1⟩
private def box143041a3 := curve143041a3.asBox
private theorem pass143041a3 : window curve143041a3 box143041a3 qs29 0 2=true := by decide +kernel
private theorem no143041a3 {u v:ℤ} : ¬ Parameters curve143041a3 u v := by
  apply misses (b:=box143041a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143041a3
private def shape143041o1 : Shape 143041:=doubleShape curve143041a2 curve143041a3 313 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no143041a2 no143041a3
theorem viaConic143041 : PowerfulEuclid.Cube.Primitive.SquareGoal 143041:=squareGoal (by decide +kernel) (clearNorm 143041 313 (by norm_num) (by decide) (by decide) [shape143041o0,shape143041o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,0,0,3,5,59,3,13,11,3,61,31,3,7,5,3,0,0,3,5,7,3,0,83,3,0,29,3,19,5]
private def accepted : List ℕ:=[142609,142657,142673,142897,142913,142993,143041]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8913+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8913 {b : ℕ} (lo : 142609≤b) (hi : b<143121) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8913,by omega⟩
  have eq : 16*(8913+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic142609
  · exact viaConic142657
  · exact viaConic142673
  · exact viaConic142897
  · exact viaConic142913
  · exact viaConic142993
  · exact viaConic143041
#print axioms conicRange8913
end PrimeQuartic191889.AllSmall
