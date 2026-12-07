import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve61729a0 : Chart := ⟨61729,15085592,2764305,29340136199915819892,44438096692260737,113925840382087382856160,10019055701994686839,15174700042860182,-19005287,-739369172048885509039909137971,204822136,7968265520620879146997438075265,338502,46,4⟩
private def box61729a0 := curve61729a0.asBox
private theorem pass61729a0 : window curve61729a0 box61729a0 qs29 0 5=true := by decide +kernel
private theorem no61729a0 {u v:ℤ} : ¬ Parameters curve61729a0 u v := by
  apply misses (b:=box61729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61729a0
private def shape61729o0 : Shape 61729:=primeShape curve61729a0 (by
  constructor
  · change Nat.Prime 61729;norm_num
  · decide +kernel) no61729a0
theorem viaConic61729 : PowerfulEuclid.Cube.Primitive.SquareGoal 61729:=squareGoal (by decide +kernel) (clearNorm 61729 61729 (by norm_num) (by decide) (by decide) [shape61729o0] (by decide +kernel))
private def curve61937a0 : Chart := ⟨61937,8634143,12769252,198529305654504543120158564606014337117844738948,40558207725876362560574920994487934250264713657,347082669465777211711072365715744059404332236361039,-63399230183209210868998580338880818305785482825,-12952038183753687443410194197968431303356738288,3886186269759311491689,-430740693501827779654868358820930127146713810198244457717467326064078687,-170799819846881072875,18931267763289519361189839421799220174793103355206303669221704503952916,337649,27,19⟩
private def box61937a0 := curve61937a0.asBox
private theorem pass61937a0 : window curve61937a0 box61937a0 qs29 0 20=true := by decide +kernel
private theorem no61937a0 {u v:ℤ} : ¬ Parameters curve61937a0 u v := by
  apply misses (b:=box61937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61937a0
private def curve61937a1 : Chart := ⟨61937,8634143,12769252,3005749793865988731905210364835235069097337765008114962405320288365108333,614054555370177374151559417112814358731855747313846947323878869375283177,5254859773784466545347861841149493572571164114707299428443407564979198849896,1250556692236726853969653130373556766332685353227047386280865925349248358,255480358073630230543898301425773835365002434362679636988612134690354899,-17212285530284244793844094603266125,-37631387539969843667030594240538519914245156085490910158093801785578810178251400931416028759618156819006428893,-2064366713882539266641693580413243,-4513345057984579263292762472854780208107487603385053646186268189550613485385322455319589873625751321224112560,337649,25,21⟩
private def box61937a1 := curve61937a1.asBox
private theorem pass61937a1 : window curve61937a1 box61937a1 qs29 0 22=true := by decide +kernel
private theorem no61937a1 {u v:ℤ} : ¬ Parameters curve61937a1 u v := by
  apply misses (b:=box61937a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61937a1
private def shape61937o0 : Shape 61937:=doubleShape curve61937a0 curve61937a1 241 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no61937a0 no61937a1
private def curve61937a2 : Chart := ⟨61937,12706913,8725628,2570300542248614831150968502321964523663029,804203194504715063203211104395615705823159,6297372761764276799034013284445375465927951192,1089542508574203172373294673283325080448438,340899265102089559483236891546843475636367,-353988118542128099,-944948973991240279615704895622546586917292790480023324658488986,42687146273402697272,113950646817727444940780490530665524244072022466461500500624700507,337649,42,9⟩
private def box61937a2 := curve61937a2.asBox
private theorem pass61937a2 : window curve61937a2 box61937a2 qs29 0 10=true := by decide +kernel
private theorem no61937a2 {u v:ℤ} : ¬ Parameters curve61937a2 u v := by
  apply misses (b:=box61937a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61937a2
private def curve61937a3 : Chart := ⟨61937,12706913,8725628,12302495615446601081690470051998240338372485898437614394456681032789,3849241017420844749109084412524622984619140456844022396043144212516,30141767282459756202810916103174860010350998549722880753389016052110899,4156926237200223794130815043988053735759680162927145229060120623533,1300631309190117512571240770120695316586752173790086152646114140161,-25853220416813194781789092748763,-263307033728668775919202106279495116958233942994955304662968222044859420555044461280930230106967300717,-43969075206192246684710681073034,-447811397639502414056414295278597463516451305489384634191994274805283496708385794269227918657850277433,337649,21,19⟩
private def box61937a3 := curve61937a3.asBox
private theorem pass61937a3 : window curve61937a3 box61937a3 qs29 0 20=true := by decide +kernel
private theorem no61937a3 {u v:ℤ} : ¬ Parameters curve61937a3 u v := by
  apply misses (b:=box61937a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61937a3
private def shape61937o1 : Shape 61937:=doubleShape curve61937a2 curve61937a3 241 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no61937a2 no61937a3
theorem viaConic61937 : PowerfulEuclid.Cube.Primitive.SquareGoal 61937:=squareGoal (by decide +kernel) (clearNorm 61937 241 (by norm_num) (by decide) (by decide) [shape61937o0,shape61937o1] (by decide +kernel))
private def curve62017a0 : Chart := ⟨62017,743948,15426297,2241,4,1859998,560,1,0,1,1,464784,337322,84,10⟩
private def box62017a0 := curve62017a0.asBox
private theorem pass62017a0 : window curve62017a0 box62017a0 qs29 0 11=true := by decide +kernel
private theorem no62017a0 {u v:ℤ} : ¬ Parameters curve62017a0 u v := by
  apply misses (b:=box62017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62017a0
private def shape62017o0 : Shape 62017:=primeShape curve62017a0 (by
  constructor
  · change Nat.Prime 62017;norm_num
  · decide +kernel) no62017a0
theorem viaConic62017 : PowerfulEuclid.Cube.Primitive.SquareGoal 62017:=squareGoal (by decide +kernel) (clearNorm 62017 62017 (by norm_num) (by decide) (by decide) [shape62017o0] (by decide +kernel))
private def curve62081a0 : Chart := ⟨62081,7700929,13414880,1248584917987452363235,9023128863309853056,3420903167322144441807491,545411170524454513849,3941514272864438347,304324343,454761214896470444490606384143085,-378298933,-565303717307683383766746926466928,337061,25,13⟩
private def box62081a0 := curve62081a0.asBox
private theorem pass62081a0 : window curve62081a0 box62081a0 qs29 0 14=true := by decide +kernel
private theorem no62081a0 {u v:ℤ} : ¬ Parameters curve62081a0 u v := by
  apply misses (b:=box62081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62081a0
private def shape62081o0 : Shape 62081:=primeShape curve62081a0 (by
  constructor
  · change Nat.Prime 62081;norm_num
  · decide +kernel) no62081a0
theorem viaConic62081 : PowerfulEuclid.Cube.Primitive.SquareGoal 62081:=squareGoal (by decide +kernel) (clearNorm 62081 62081 (by norm_num) (by decide) (by decide) [shape62081o0] (by decide +kernel))
private def curve62129a0 : Chart := ⟨62129,14787992,4597175,106355344988,296740963,408634672410580,-48205482527,-134497625,1016,-188176781035741437,-12293,2276827922512174690,336866,42,5⟩
private def box62129a0 := curve62129a0.asBox
private theorem pass62129a0 : window curve62129a0 box62129a0 qs29 0 6=true := by decide +kernel
private theorem no62129a0 {u v:ℤ} : ¬ Parameters curve62129a0 u v := by
  apply misses (b:=box62129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62129a0
private def shape62129o0 : Shape 62129:=primeShape curve62129a0 (by
  constructor
  · change Nat.Prime 62129;norm_num
  · decide +kernel) no62129a0
theorem viaConic62129 : PowerfulEuclid.Cube.Primitive.SquareGoal 62129:=squareGoal (by decide +kernel) (clearNorm 62129 62129 (by norm_num) (by decide) (by decide) [shape62129o0] (by decide +kernel))
private def shape62177o0 : Shape 62177:=badShape 62177 97 2467663 15306392 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve62177a0 : Chart := ⟨62177,10889408,11036113,6821139810285104396285218760318323857,1811422725040545552796284916251025984,14078608132044956557213602990825047516216,-1965097694452149506560347267629742691,-521851584875610962230778752536952399,20866866294373224,-84633860060923204281391476965208271093182096516910362707,-14343268237670821,58174818380403075826133234194417727006634005708204892752,336671,30,15⟩
private def box62177a0 := curve62177a0.asBox
private theorem pass62177a0 : window curve62177a0 box62177a0 qs29 0 16=true := by decide +kernel
private theorem no62177a0 {u v:ℤ} : ¬ Parameters curve62177a0 u v := by
  apply misses (b:=box62177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62177a0
private def curve62177a1 : Chart := ⟨62177,10889408,11036113,1692914495049324675155315682027258589914479920993859344857,449570581042616530925658135521459870032388350284408125504,3494119815711945952060956204316464565517714225007480424231544,-411287763856008646829214703072042960353978337406677115528,-109221629038669755161781785531635621256541917056464739223,145678188944954452830561735,-123663943759710591686429443168171732323550655302696291235128906005307309721881242731977,672974579663722895718161207,-571277630330068100979188995825087904837289727036612763867922051512593445619255127426384,336671,32,14⟩
private def box62177a1 := curve62177a1.asBox
private theorem pass62177a1 : window curve62177a1 box62177a1 qs29 0 15=true := by decide +kernel
private theorem no62177a1 {u v:ℤ} : ¬ Parameters curve62177a1 u v := by
  apply misses (b:=box62177a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62177a1
private def shape62177o1 : Shape 62177:=doubleShape curve62177a0 curve62177a1 97 641 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no62177a0 no62177a1
theorem viaConic62177 : PowerfulEuclid.Cube.Primitive.SquareGoal 62177:=squareGoal (by decide +kernel) (clearNorm 62177 97 (by norm_num) (by decide) (by decide) [shape62177o0,shape62177o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,5,3,163,61,3,5,13,3,7,199,3,19,0,3,31,5,3,0,0,3,5,0,3,179,0,3,11,0,3,7]
private def accepted : List ℕ:=[61729,61937,62017,62033,62081,62129,62177]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3857+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3857 {b : ℕ} (lo : 61713≤b) (hi : b<62225) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3857,by omega⟩
  have eq : 16*(3857+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic61729
  · exact viaConic61937
  · exact viaConic62017
  · have sz:(62033:ℕ).primeFactors.card=3:=by decide +kernel
    omega
  · exact viaConic62081
  · exact viaConic62129
  · exact viaConic62177
#print axioms conicRange3857
end PrimeQuartic191889.AllSmall
