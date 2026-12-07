import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve70481a0 : Chart := ⟨70481,18406105,3366704,510083921,58445008,2127297877771,77416363,8870305,66,21309014896721,-841,-271528508002157,306460,41,4⟩
private def box70481a0 := curve70481a0.asBox
private theorem pass70481a0 : window curve70481a0 box70481a0 qs29 0 5=true := by decide +kernel
private theorem no70481a0 {u v:ℤ} : ¬ Parameters curve70481a0 u v := by
  apply misses (b:=box70481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70481a0
private def shape70481o0 : Shape 70481:=primeShape curve70481a0 (by
  constructor
  · change Nat.Prime 70481;norm_num
  · decide +kernel) no70481a0
theorem viaConic70481 : PowerfulEuclid.Cube.Primitive.SquareGoal 70481:=squareGoal (by decide +kernel) (clearNorm 70481 70481 (by norm_num) (by decide) (by decide) [shape70481o0] (by decide +kernel))
private def curve70529a0 : Chart := ⟨70529,16671265,8538392,423127467785,100085041744,1447271362544665,128913440951,30492719337,-2919,-1287096310762262276,-11293,-4979506213579386051,306303,26,9⟩
private def box70529a0 := curve70529a0.asBox
private theorem pass70529a0 : window curve70529a0 box70529a0 qs29 0 10=true := by decide +kernel
private theorem no70529a0 {u v:ℤ} : ¬ Parameters curve70529a0 u v := by
  apply misses (b:=box70529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70529a0
private def shape70529o0 : Shape 70529:=primeShape curve70529a0 (by
  constructor
  · change Nat.Prime 70529;norm_num
  · decide +kernel) no70529a0
theorem viaConic70529 : PowerfulEuclid.Cube.Primitive.SquareGoal 70529:=squareGoal (by decide +kernel) (clearNorm 70529 70529 (by norm_num) (by decide) (by decide) [shape70529o0] (by decide +kernel))
private def curve70561a0 : Chart := ⟨70561,17836884,5758345,19250547802681797526320763046930407675930645,10857051831274251042213702777503504187824616,45831070746889300528067623889504854786299451014,9105967642019064257995563100905880251117699,5135644121749844311110609879230483415242773,6850814354767725112,148520093169668230521801659142015953402810599103101450822339316299,-145378408556638162651,-3151685867631724856755563748607319307872640529261866863759072272979,306199,69,6⟩
private def box70561a0 := curve70561a0.asBox
private theorem pass70561a0 : window curve70561a0 box70561a0 qs29 0 7=true := by decide +kernel
private theorem no70561a0 {u v:ℤ} : ¬ Parameters curve70561a0 u v := by
  apply misses (b:=box70561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70561a0
private def curve70561a1 : Chart := ⟨70561,17836884,5758345,91862521820227229155920546945679004466214987850862890470052069,51809235299262542149443183776054696635776694212923635332613320,218703269107838487758336928052904459550916979532856680707826839382,-11052023184070100581541930828481329579530252488284502957970389,-6233193453984978878461468839953927340785864085263765667052891,62543063957827129946561109502,-1645651431301200490976837785117152489072207741227653168776020855800867732427402905967654118353,-45980493405273019163312937683,1209852220149398094488094644989454942920669464544650518221282925476035129891746047341512552799,306199,33,12⟩
private def box70561a1 := curve70561a1.asBox
private theorem pass70561a1 : window curve70561a1 box70561a1 qs29 0 13=true := by decide +kernel
private theorem no70561a1 {u v:ℤ} : ¬ Parameters curve70561a1 u v := by
  apply misses (b:=box70561a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70561a1
private def shape70561o0 : Shape 70561:=doubleShape curve70561a0 curve70561a1 41 1721 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no70561a0 no70561a1
private def curve70561a2 : Chart := ⟨70561,17596215,6456484,49248920846971185369564434500640785169534060,9226020725764059017632157996891845312140543,187919618682798192570896183907866343795279955845,8534221715295086993811066836477611595752713,1598753943629213562565868147326085500416986,50024133520889665454,1628991807806477166693319494392691307541211603945222253069263969209,97147853938915380981,3163534219865861116295933796306176334254570626544452631271250340945,306199,24,8⟩
private def box70561a2 := curve70561a2.asBox
private theorem pass70561a2 : window curve70561a2 box70561a2 qs29 0 9=true := by decide +kernel
private theorem no70561a2 {u v:ℤ} : ¬ Parameters curve70561a2 u v := by
  apply misses (b:=box70561a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70561a2
private def curve70561a3 : Chart := ⟨70561,17596215,6456484,2011629309758521537925734763057999366380292436929402684222303,376847520394045109848311763184540694576592369944865541689611,7675794846316526180752542475481129541167926660092082026272129724,894722847433918228076448888915910409862249279035201726907223,167612434785933002641986215064235256431086945949292874959618,13758369378090392920829756753,46971117907633277084753319443903046703182030869731556685787908595199791526905332145733209069,-2378895408171274791710952548,-8121556678444791221909490661000336647314304661873353336475079996663342699565543772649622021,306199,22,10⟩
private def box70561a3 := curve70561a3.asBox
private theorem pass70561a3 : window curve70561a3 box70561a3 qs29 0 11=true := by decide +kernel
private theorem no70561a3 {u v:ℤ} : ¬ Parameters curve70561a3 u v := by
  apply misses (b:=box70561a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70561a3
private def shape70561o1 : Shape 70561:=doubleShape curve70561a2 curve70561a3 41 1721 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no70561a2 no70561a3
theorem viaConic70561 : PowerfulEuclid.Cube.Primitive.SquareGoal 70561:=squareGoal (by decide +kernel) (clearNorm 70561 41 (by norm_num) (by decide) (by decide) [shape70561o0,shape70561o1] (by decide +kernel))
private def curve70657a0 : Chart := ⟨70657,17638632,6451937,400938914876219,33454653331734,1625614047310994166,146458099460920,12220577158499,-8283,-4918586215360921355935,888493,527602248248783182216438,305887,43,4⟩
private def box70657a0 := curve70657a0.asBox
private theorem pass70657a0 : window curve70657a0 box70657a0 qs29 0 5=true := by decide +kernel
private theorem no70657a0 {u v:ℤ} : ¬ Parameters curve70657a0 u v := by
  apply misses (b:=box70657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70657a0
private def shape70657o0 : Shape 70657:=primeShape curve70657a0 (by
  constructor
  · change Nat.Prime 70657;norm_num
  · decide +kernel) no70657a0
theorem viaConic70657 : PowerfulEuclid.Cube.Primitive.SquareGoal 70657:=squareGoal (by decide +kernel) (clearNorm 70657 70657 (by norm_num) (by decide) (by decide) [shape70657o0] (by decide +kernel))
private def curve70753a0 : Chart := ⟨70753,18794071,985644,1976783219169484,38126435844393,8559507700626816829,967446018766203,18659238003295,-472268,-1978358542631538773183591,233967,980101580339708030494222,305576,17,8⟩
private def box70753a0 := curve70753a0.asBox
private theorem pass70753a0 : window curve70753a0 box70753a0 qs29 0 9=true := by decide +kernel
private theorem no70753a0 {u v:ℤ} : ¬ Parameters curve70753a0 u v := by
  apply misses (b:=box70753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70753a0
private def shape70753o0 : Shape 70753:=primeShape curve70753a0 (by
  constructor
  · change Nat.Prime 70753;norm_num
  · decide +kernel) no70753a0
theorem viaConic70753 : PowerfulEuclid.Cube.Primitive.SquareGoal 70753:=squareGoal (by decide +kernel) (clearNorm 70753 70753 (by norm_num) (by decide) (by decide) [shape70753o0] (by decide +kernel))
private def curve70769a0 : Chart := ⟨70769,16929047,8236280,142600663197504,2495274466219,581622307169912945,28302401284349,495244956608,162407,18747680253389566725479,64494,7444955514615174939461,305524,14,13⟩
private def box70769a0 := curve70769a0.asBox
private theorem pass70769a0 : window curve70769a0 box70769a0 qs29 0 14=true := by decide +kernel
private theorem no70769a0 {u v:ℤ} : ¬ Parameters curve70769a0 u v := by
  apply misses (b:=box70769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70769a0
private def shape70769o0 : Shape 70769:=primeShape curve70769a0 (by
  constructor
  · change Nat.Prime 70769;norm_num
  · decide +kernel) no70769a0
theorem viaConic70769 : PowerfulEuclid.Cube.Primitive.SquareGoal 70769:=squareGoal (by decide +kernel) (clearNorm 70769 70769 (by norm_num) (by decide) (by decide) [shape70769o0] (by decide +kernel))
private def curve70849a0 : Chart := ⟨70849,15041780,11374407,529782848831491486,55500904179695,2054532903448188070440,-106348102221799435,-11141198406334,-5297663,2184888500826363125920681122,11919074,-4915723730085980034728505083,305265,17,13⟩
private def box70849a0 := curve70849a0.asBox
private theorem pass70849a0 : window curve70849a0 box70849a0 qs29 0 14=true := by decide +kernel
private theorem no70849a0 {u v:ℤ} : ¬ Parameters curve70849a0 u v := by
  apply misses (b:=box70849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70849a0
private def shape70849o0 : Shape 70849:=primeShape curve70849a0 (by
  constructor
  · change Nat.Prime 70849;norm_num
  · decide +kernel) no70849a0
theorem viaConic70849 : PowerfulEuclid.Cube.Primitive.SquareGoal 70849:=squareGoal (by decide +kernel) (clearNorm 70849 70849 (by norm_num) (by decide) (by decide) [shape70849o0] (by decide +kernel))
private def curve70913a0 : Chart := ⟨70913,16984991,8252696,84296441836425481,473548847683625,346454615260076995876,10263958506069113,57659441102546,716000,30204038675211922309693309,8290411,349726109605310541965679910,305059,29,6⟩
private def box70913a0 := curve70913a0.asBox
private theorem pass70913a0 : window curve70913a0 box70913a0 qs29 0 7=true := by decide +kernel
private theorem no70913a0 {u v:ℤ} : ¬ Parameters curve70913a0 u v := by
  apply misses (b:=box70913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70913a0
private def shape70913o0 : Shape 70913:=primeShape curve70913a0 (by
  constructor
  · change Nat.Prime 70913;norm_num
  · decide +kernel) no70913a0
theorem viaConic70913 : PowerfulEuclid.Cube.Primitive.SquareGoal 70913:=squareGoal (by decide +kernel) (clearNorm 70913 70913 (by norm_num) (by decide) (by decide) [shape70913o0] (by decide +kernel))
private def ws : Array ℕ:=#[67,11,3,5,0,3,107,0,3,0,13,3,7,5,3,0,29,3,5,7,3,0,0,3,101,23,3,0,5,3,31,0]
private def accepted : List ℕ:=[70481,70529,70561,70657,70753,70769,70849,70913]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4401+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4401 {b : ℕ} (lo : 70417≤b) (hi : b<70929) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4401,by omega⟩
  have eq : 16*(4401+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic70481
  · exact viaConic70529
  · exact viaConic70561
  · exact viaConic70657
  · exact viaConic70753
  · exact viaConic70769
  · exact viaConic70849
  · exact viaConic70913
#print axioms conicRange4401
end PrimeQuartic191889.AllSmall
