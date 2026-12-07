import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape147313o0 : Shape 147313:=badShape 147313 41 18894304 53290359 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve147313a0 : Chart := ⟨147313,47719529,30326616,393742900575790122849729538594730144174554122505,22530073362147781994476952549654908754549485927,2614544582451744655631639341357267114737597250927692,-8052216274208051441998554232238867544369596198,-460749954146455484833541635979472632012620609,818009417938673294972,-43737811680055297696605773838055364342559571277311055242768398936917531,21454079105329823229669,-1147119398750338234936231034774408213306022241207117373580905768584543670,176298,30,2⟩
private def box147313a0 := curve147313a0.asBox
private theorem pass147313a0 : window curve147313a0 box147313a0 qs29 0 3=true := by decide +kernel
private theorem no147313a0 {u v:ℤ} : ¬ Parameters curve147313a0 u v := by
  apply misses (b:=box147313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147313a0
private def curve147313a1 : Chart := ⟨147313,47719529,30326616,573505734575435963376519516517706785540284614858381327157915837,32816150471977076624238966464003933633790325926169120395367784,3808211676074939424553973500674019955405200751164350504290649566311,-162165046277533122550547112534479483456865487421430393665899466,-9279127023687455676115276465151250807658492652419494589246139,-235378557165216175282607572393,253458851210848181297087636585496670896719727468979801772116658031199849013452735955671134528042,3287426072365420581416422991,-3539945378955968045058537593259523176282336729203146389284103826294516911934041841441314815597,176298,9,7⟩
private def box147313a1 := curve147313a1.asBox
private theorem pass147313a1 : window curve147313a1 box147313a1 qs29 0 8=true := by decide +kernel
private theorem no147313a1 {u v:ℤ} : ¬ Parameters curve147313a1 u v := by
  apply misses (b:=box147313a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147313a1
private def shape147313o1 : Shape 147313:=doubleShape curve147313a0 curve147313a1 41 3593 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no147313a0 no147313a1
theorem viaConic147313 : PowerfulEuclid.Cube.Primitive.SquareGoal 147313:=squareGoal (by decide +kernel) (clearNorm 147313 41 (by norm_num) (by decide) (by decide) [shape147313o0,shape147313o1] (by decide +kernel))
private def curve147377a0 : Chart := ⟨147377,50067992,26348087,56796273293260339,9339465970145714,359430703657870854386,16032309887664636,2636321081236195,508709,51613207929792943317325589,2793102,283385893104152923509331931,176240,9,8⟩
private def box147377a0 := curve147377a0.asBox
private theorem pass147377a0 : window curve147377a0 box147377a0 qs29 0 9=true := by decide +kernel
private theorem no147377a0 {u v:ℤ} : ¬ Parameters curve147377a0 u v := by
  apply misses (b:=box147377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147377a0
private def shape147377o0 : Shape 147377:=primeShape curve147377a0 (by
  constructor
  · change Nat.Prime 147377;norm_num
  · decide +kernel) no147377a0
theorem viaConic147377 : PowerfulEuclid.Cube.Primitive.SquareGoal 147377:=squareGoal (by decide +kernel) (clearNorm 147377 147377 (by norm_num) (by decide) (by decide) [shape147377o0] (by decide +kernel))
private def curve147409a0 : Chart := ⟨147409,38582065,41406948,122870315822215657429,12118845064867680951,673422391229220194070196,24797300053848859101,2445787132300139788,35186818,4782169549717617677287479561611,-123741803,-16817499164992871826381824872013,176211,12,7⟩
private def box147409a0 := curve147409a0.asBox
private theorem pass147409a0 : window curve147409a0 box147409a0 qs29 0 8=true := by decide +kernel
private theorem no147409a0 {u v:ℤ} : ¬ Parameters curve147409a0 u v := by
  apply misses (b:=box147409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147409a0
private def shape147409o0 : Shape 147409:=primeShape curve147409a0 (by
  constructor
  · change Nat.Prime 147409;norm_num
  · decide +kernel) no147409a0
theorem viaConic147409 : PowerfulEuclid.Cube.Primitive.SquareGoal 147409:=squareGoal (by decide +kernel) (clearNorm 147409 147409 (by norm_num) (by decide) (by decide) [shape147409o0] (by decide +kernel))
private def curve147457a0 : Chart := ⟨147457,56621952,442367,179691456087,62304032632,1264344730242972,54893418446,19033077079,-2617,-1010792648163372886,4437,1713751234199803399,176168,8,7⟩
private def box147457a0 := curve147457a0.asBox
private theorem pass147457a0 : window curve147457a0 box147457a0 qs29 0 8=true := by decide +kernel
private theorem no147457a0 {u v:ℤ} : ¬ Parameters curve147457a0 u v := by
  apply misses (b:=box147457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147457a0
private def shape147457o0 : Shape 147457:=primeShape curve147457a0 (by
  constructor
  · change Nat.Prime 147457;norm_num
  · decide +kernel) no147457a0
theorem viaConic147457 : PowerfulEuclid.Cube.Primitive.SquareGoal 147457:=squareGoal (by decide +kernel) (clearNorm 147457 147457 (by norm_num) (by decide) (by decide) [shape147457o0] (by decide +kernel))
private def shape147473o0 : Shape 147473:=badShape 147473 89 505636 56630639 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape147473o1 : Shape 147473:=badShape 147473 89 12299924 55281071 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic147473 : PowerfulEuclid.Cube.Primitive.SquareGoal 147473:=squareGoal (by decide +kernel) (clearNorm 147473 89 (by norm_num) (by decide) (by decide) [shape147473o0,shape147473o1] (by decide +kernel))
private def curve147617a0 : Chart := ⟨147617,46117528,33013073,32410492982910963118,4129739513446727663,197027361791633531700326,13544592246781835581,1725849644575053078,-41719699,-3435168201448003048329387783118,56353517,4640105616249998936954985606093,176025,10,8⟩
private def box147617a0 := curve147617a0.asBox
private theorem pass147617a0 : window curve147617a0 box147617a0 qs29 0 9=true := by decide +kernel
private theorem no147617a0 {u v:ℤ} : ¬ Parameters curve147617a0 u v := by
  apply misses (b:=box147617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147617a0
private def shape147617o0 : Shape 147617:=primeShape curve147617a0 (by
  constructor
  · change Nat.Prime 147617;norm_num
  · decide +kernel) no147617a0
theorem viaConic147617 : PowerfulEuclid.Cube.Primitive.SquareGoal 147617:=squareGoal (by decide +kernel) (clearNorm 147617 147617 (by norm_num) (by decide) (by decide) [shape147617o0] (by decide +kernel))
private def curve147713a0 : Chart := ⟨147713,14049376,55005311,12496088360159461947975024467527,635453173597863434095012298640,36257538906747847203611008546357688,-2190242767921599268683113782611,-111378591260840627260526900057,-20337857799091,129247364368846009227814743092322443106171380550,5140257113007,-32666404229852661647110953943654607232157142339,175939,13,12⟩
private def box147713a0 := curve147713a0.asBox
private theorem pass147713a0 : window curve147713a0 box147713a0 qs29 0 13=true := by decide +kernel
private theorem no147713a0 {u v:ℤ} : ¬ Parameters curve147713a0 u v := by
  apply misses (b:=box147713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147713a0
private def curve147713a1 : Chart := ⟨147713,14049376,55005311,6893984052932439724015673226620680001388679,350567516437761856293710309245117748485520,20003096223227468891575468994975137890877579016,-1272691984409819479476685294860462680072418,-64717943171773900332772638215840299466921,-15365647384882771888,56741540328718007623450705438527267384284082835395415970697964557,-14543709152931267093,53706325464821318125760947456796159166488090687576406663842377475,175939,14,10⟩
private def box147713a1 := curve147713a1.asBox
private theorem pass147713a1 : window curve147713a1 box147713a1 qs29 0 11=true := by decide +kernel
private theorem no147713a1 {u v:ℤ} : ¬ Parameters curve147713a1 u v := by
  apply misses (b:=box147713a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147713a1
private def shape147713o0 : Shape 147713:=doubleShape curve147713a0 curve147713a1 17 8689 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no147713a0 no147713a1
private def curve147713a2 : Chart := ⟨147713,53309896,19519841,982667704455511989030944332602325208623585333,647963668357220796070666021202432067574773204,2058534383545088903052384128560315614169146866728,-298546542553563197795231052613399077635743198,-196859337099675498755121275179307088880212827,138166939233992469525,-86410720272066677428474760904593402601281054733892696702648889844491,-148491140123805533914,92867558934544442594117772948046717445214431231599166828925991610531,175939,19,14⟩
private def box147713a2 := curve147713a2.asBox
private theorem pass147713a2 : window curve147713a2 box147713a2 qs29 0 15=true := by decide +kernel
private theorem no147713a2 {u v:ℤ} : ¬ Parameters curve147713a2 u v := by
  apply misses (b:=box147713a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147713a2
private def curve147713a3 : Chart := ⟨147713,53309896,19519841,23419776969821476678230980728817970852727434424697983658564465357,15442824190344277802028869357138424950435932606051848854647147476,49060751594594147479311360824802238050138236357588767171948680703328,4162428128866359266041260026439722732699352201131480052266087139,2744673695307050997224766877956827918197553279782780585326959345,645028604921541213332239200905,5624412498499965130029679286072044355454101378931727292497000512420476865469422040351384927394036,858238555318390260054807108671,7483524948191183220832459179403992822129813093419728797068292844626880370462225806547142459768051,175939,17,16⟩
private def box147713a3 := curve147713a3.asBox
private theorem pass147713a3 : window curve147713a3 box147713a3 qs29 0 17=true := by decide +kernel
private theorem no147713a3 {u v:ℤ} : ¬ Parameters curve147713a3 u v := by
  apply misses (b:=box147713a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147713a3
private def shape147713o1 : Shape 147713:=doubleShape curve147713a2 curve147713a3 17 8689 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no147713a2 no147713a3
theorem viaConic147713 : PowerfulEuclid.Cube.Primitive.SquareGoal 147713:=squareGoal (by decide +kernel) (clearNorm 147713 17 (by norm_num) (by decide) (by decide) [shape147713o0,shape147713o1] (by decide +kernel))
private def ws : Array ℕ:=#[7,29,3,5,31,3,0,7,3,23,0,3,0,5,3,0,0,3,5,11,3,7,173,3,67,0,3,19,5,3,11,0]
private def accepted : List ℕ:=[147313,147377,147409,147457,147473,147617,147713]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9201+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9201 {b : ℕ} (lo : 147217≤b) (hi : b<147729) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9201,by omega⟩
  have eq : 16*(9201+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic147313
  · exact viaConic147377
  · exact viaConic147409
  · exact viaConic147457
  · exact viaConic147473
  · exact viaConic147617
  · exact viaConic147713
#print axioms conicRange9201
end PrimeQuartic191889.AllSmall
