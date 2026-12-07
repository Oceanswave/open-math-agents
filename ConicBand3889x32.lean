import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve62273a0 : Chart := ⟨62273,15304016,2697631,15118153748663083,674303553469000,58616593470569602832,4761725604572669,212383638186747,1721893,31790132927610030816584410,-713255,-13168339299412038105784107,336281,16,12⟩
private def box62273a0 := curve62273a0.asBox
private theorem pass62273a0 : window curve62273a0 box62273a0 qs29 0 13=true := by decide +kernel
private theorem no62273a0 {u v:ℤ} : ¬ Parameters curve62273a0 u v := by
  apply misses (b:=box62273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62273a0
private def shape62273o0 : Shape 62273:=primeShape curve62273a0 (by
  constructor
  · change Nat.Prime 62273;norm_num
  · decide +kernel) no62273a0
theorem viaConic62273 : PowerfulEuclid.Cube.Primitive.SquareGoal 62273:=squareGoal (by decide +kernel) (clearNorm 62273 62273 (by norm_num) (by decide) (by decide) [shape62273o0] (by decide +kernel))
private def curve62401a0 : Chart := ⟨62401,3712060,15139449,89379001,4352670,133432514020,-40624614,-1978379,-65,3942110345497,-38,2304618355829,335764,30,17⟩
private def box62401a0 := curve62401a0.asBox
private theorem pass62401a0 : window curve62401a0 box62401a0 qs29 0 18=true := by decide +kernel
private theorem no62401a0 {u v:ℤ} : ¬ Parameters curve62401a0 u v := by
  apply misses (b:=box62401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62401a0
private def shape62401o0 : Shape 62401:=primeShape curve62401a0 (by
  constructor
  · change Nat.Prime 62401;norm_num
  · decide +kernel) no62401a0
theorem viaConic62401 : PowerfulEuclid.Cube.Primitive.SquareGoal 62401:=squareGoal (by decide +kernel) (clearNorm 62401 62401 (by norm_num) (by decide) (by decide) [shape62401o0] (by decide +kernel))
private def curve62417a0 : Chart := ⟨62417,12338183,9536168,139971928,12338183,454879385389,-18579143,-1637706,-13,784918093974,-259,15637983564559,335699,27,10⟩
private def box62417a0 := curve62417a0.asBox
private theorem pass62417a0 : window curve62417a0 box62417a0 qs29 0 11=true := by decide +kernel
private theorem no62417a0 {u v:ℤ} : ¬ Parameters curve62417a0 u v := by
  apply misses (b:=box62417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62417a0
private def shape62417o0 : Shape 62417:=primeShape curve62417a0 (by
  constructor
  · change Nat.Prime 62417;norm_num
  · decide +kernel) no62417a0
theorem viaConic62417 : PowerfulEuclid.Cube.Primitive.SquareGoal 62417:=squareGoal (by decide +kernel) (clearNorm 62417 62417 (by norm_num) (by decide) (by decide) [shape62417o0] (by decide +kernel))
private def curve62497a0 : Chart := ⟨62497,15340977,2959712,518882759,70929999,1958405513676,-204552087,-27961768,37,-28565315263337,-477,368260956232750,335377,20,11⟩
private def box62497a0 := curve62497a0.asBox
private theorem pass62497a0 : window curve62497a0 box62497a0 qs29 0 12=true := by decide +kernel
private theorem no62497a0 {u v:ℤ} : ¬ Parameters curve62497a0 u v := by
  apply misses (b:=box62497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62497a0
private def shape62497o0 : Shape 62497:=primeShape curve62497a0 (by
  constructor
  · change Nat.Prime 62497;norm_num
  · decide +kernel) no62497a0
theorem viaConic62497 : PowerfulEuclid.Cube.Primitive.SquareGoal 62497:=squareGoal (by decide +kernel) (clearNorm 62497 62497 (by norm_num) (by decide) (by decide) [shape62497o0] (by decide +kernel))
private def curve62561a0 : Chart := ⟨62561,15593641,1301740,239848342122418544731514961350846546077,209827826601142082282914054027525301268,281924732770799968387236384544540867572895,-61092281247315553652919281380516038772,-53445691901790124922427205373108052635,25461151907052727,-1828356360771021047291923466011401592922221863493434895704,-218133689113865833,15664103472055024340603982795630134054695296271129197614753,335120,58,18⟩
private def box62561a0 := curve62561a0.asBox
private theorem pass62561a0 : window curve62561a0 box62561a0 qs29 0 19=true := by decide +kernel
private theorem no62561a0 {u v:ℤ} : ¬ Parameters curve62561a0 u v := by
  apply misses (b:=box62561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62561a0
private def curve62561a1 : Chart := ⟨62561,15593641,1301740,357465211144977041106157643747473985177020743530902740459085,312723230339379989464675809284057104821519397607122905142572,420175029083526013103287967126550989545695452947377499313699791,35243236049736396849944014456500788527647801534891139117827,30832031429813512853284401108380496194488386041246803133977,4519387188529286901128711407,187219803633660460439244168136944315933589852625085983748864384734083416338507242046252956,-4580347806713279710006573647,-189745153750765109380624606344687992949160682538351075308701653720079779592301733907736333,335120,36,32⟩
private def box62561a1 := curve62561a1.asBox
private theorem pass62561a1 : window curve62561a1 box62561a1 qs29 0 33=true := by decide +kernel
private theorem no62561a1 {u v:ℤ} : ¬ Parameters curve62561a1 u v := by
  apply misses (b:=box62561a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62561a1
private def shape62561o0 : Shape 62561:=doubleShape curve62561a0 curve62561a1 73 857 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no62561a0 no62561a1
private def curve62561a2 : Chart := ⟨62561,12312484,9657065,15359605481994702724743201292109101914390205,1921885709811263737668299937473888742886512,47844650831699118523622533122911724135956009098,-5837366609135747774444419311873640456525463,-730406225744444254667082827741222642666171,45348954314991393439,-824589073004546824988623815806592702130668044246516908049920327756,-27946534503732869894,508157405792809706039208284976533698196148255594646613012049734617,335120,17,17⟩
private def box62561a2 := curve62561a2.asBox
private theorem pass62561a2 : window curve62561a2 box62561a2 qs29 0 18=true := by decide +kernel
private theorem no62561a2 {u v:ℤ} : ¬ Parameters curve62561a2 u v := by
  apply misses (b:=box62561a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62561a2
private def curve62561a3 : Chart := ⟨62561,12312484,9657065,153882796942673711825903414819593180148855977876663595896344142861,19254735987626423039768451897303872075905646706675352637766346800,479339700317052680051897818822978661492329838274097413679230159882442,62424943143578637234110018680080211034318050297210427330396401344,7810982274516179594455152403133372422843868165942327776465247941,-1550614318533668728421266756388,-301519409635034785138260477780070713016333856670353041739104627707279649291158385368386542325856711,-6188855346378182782428515789933,-1203432722149250770442667427087306664475564539017435697129669643398281304552659141110627768640694903,335120,19,16⟩
private def box62561a3 := curve62561a3.asBox
private theorem pass62561a3 : window curve62561a3 box62561a3 qs29 0 17=true := by decide +kernel
private theorem no62561a3 {u v:ℤ} : ¬ Parameters curve62561a3 u v := by
  apply misses (b:=box62561a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62561a3
private def shape62561o1 : Shape 62561:=doubleShape curve62561a2 curve62561a3 73 857 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no62561a2 no62561a3
theorem viaConic62561 : PowerfulEuclid.Cube.Primitive.SquareGoal 62561:=squareGoal (by decide +kernel) (clearNorm 62561 73 (by norm_num) (by decide) (by decide) [shape62561o0,shape62561o1] (by decide +kernel))
private def curve62609a0 : Chart := ⟨62609,15653248,629305,21791048910372116168740500587896777763508631,16432678866761726987176609961230475944051008,52491519632491072034490007739427558152455732576,4544891946905440812868612216199219097527830,3427313212632004483626350836512026888236711,-809313896594325959,-8860364134687771071976574514203324420500821966104403893363507301,-76294715636533847358,-835274131504250954234430447496169045592789947569180946696953877201,334927,29,16⟩
private def box62609a0 := curve62609a0.asBox
private theorem pass62609a0 : window curve62609a0 box62609a0 qs29 0 17=true := by decide +kernel
private theorem no62609a0 {u v:ℤ} : ¬ Parameters curve62609a0 u v := by
  apply misses (b:=box62609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62609a0
private def curve62609a1 : Chart := ⟨62609,15653248,629305,530724593469344739099275624971610525594824133803633061189271119,400220606499729942289399548347861795842778500997333782024823904,1278439625927407335138378868261610316431847051982819045696136209400,-142452928513670303817331004437725551052728881947298684433165838,-107424072954133630150863102383691435829018381605836733892838929,66365769953950129862060449097,-22773329476658333049691466246225940079329823866852470200192749699916721233500810644044282978743,-319413808350718203692374381640,109606441724588878998636984309195631125414129656515104327844251604855540651233786063667182012593,334927,24,20⟩
private def box62609a1 := curve62609a1.asBox
private theorem pass62609a1 : window curve62609a1 box62609a1 qs29 0 21=true := by decide +kernel
private theorem no62609a1 {u v:ℤ} : ¬ Parameters curve62609a1 u v := by
  apply misses (b:=box62609a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62609a1
private def shape62609o0 : Shape 62609:=doubleShape curve62609a0 curve62609a1 137 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no62609a0 no62609a1
private def shape62609o1 : Shape 62609:=badShape 62609 137 7257080 13883623 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic62609 : PowerfulEuclid.Cube.Primitive.SquareGoal 62609:=squareGoal (by decide +kernel) (clearNorm 62609 137 (by norm_num) (by decide) (by decide) [shape62609o0,shape62609o1] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,13,0,3,5,7,3,23,47,3,0,0,3,197,5,3,0,11,3,5,0,3,53,0,3,37,7,3,11,5,3]
private def accepted : List ℕ:=[62273,62401,62417,62497,62561,62609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3889+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3889 {b : ℕ} (lo : 62225≤b) (hi : b<62737) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3889,by omega⟩
  have eq : 16*(3889+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic62273
  · exact viaConic62401
  · exact viaConic62417
  · exact viaConic62497
  · exact viaConic62561
  · exact viaConic62609
#print axioms conicRange3889
end PrimeQuartic191889.AllSmall
