import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve104257a0 : Chart := ⟨104257,6159457,33095088,35868911302936609681470292391534984647919367509,594327241945915872253110410248339382000421372,80693354550140250916180767162823011428165963766659,5929188755634148830476070378314842450871086926,98243249435459686112858353611313194667864997,-1465784370296678090739,-19551718593411863586684827936216635509433525854538989309558939520541849,70910805409324376236,945860892427637059195824803662111066862831460952262365646394520745535,228480,16,14⟩
private def box104257a0 := curve104257a0.asBox
private theorem pass104257a0 : window curve104257a0 box104257a0 qs29 0 15=true := by decide +kernel
private theorem no104257a0 {u v:ℤ} : ¬ Parameters curve104257a0 u v := by
  apply misses (b:=box104257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104257a0
private def curve104257a1 : Chart := ⟨104257,6159457,33095088,28473911899560642145898061994046494617896282149250703552154137891136781,471796352661849206621861482682411427127247224674700239999376836714484,64057017201762517258831572055812235243273586648789973452786574999743914059,11549512322622897628565756564162176640681739973143454626161233702484778,191368780238469625842026708107351915586016061563385464400728261714413,-671989562893012260055191471405142,-17460060707353077621799909484423806658839441355871640853939370331653927976630671735292692679313386350909013,-1277155561458904497364562704343349,-33183869016960229495049693993282163771476682319985099769687948378885667885822932512435410668742668953492708,228480,20,11⟩
private def box104257a1 := curve104257a1.asBox
private theorem pass104257a1 : window curve104257a1 box104257a1 qs29 0 12=true := by decide +kernel
private theorem no104257a1 {u v:ℤ} : ¬ Parameters curve104257a1 u v := by
  apply misses (b:=box104257a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104257a1
private def shape104257o0 : Shape 104257:=doubleShape curve104257a0 curve104257a1 137 761 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no104257a0 no104257a1
private def curve104257a2 : Chart := ⟨104257,11157128,31760703,55879908622081021811422046889488705157599964828,3268351405617485508708984122793147206562443021,152047437513469951481297953747499119252552303441076,-22453375197927174938056961916427607321640942989,-1313272018487225675567019814240297085776173606,-546451287558195747002,33385393937227818103041488350657805510144996809895086236059319765991017,3962800509130784430173,-242106952813957102034437962819361910346023895796644058661525048205959471,228480,30,6⟩
private def box104257a2 := curve104257a2.asBox
private theorem pass104257a2 : window curve104257a2 box104257a2 qs29 0 7=true := by decide +kernel
private theorem no104257a2 {u v:ℤ} : ¬ Parameters curve104257a2 u v := by
  apply misses (b:=box104257a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104257a2
private def curve104257a3 : Chart := ⟨104257,11157128,31760703,5338644599240647326735915421997711346202459026189340350528122889148206,312251165226951217713338546677958170398795848237517104085208988985781,14526280574283386694568180397167540016427837663454563643894613177674182422,899407406772331010751046715388200641137831044525461297599173948939681,52605301880997440936828419466995698665917553958253324059692601744077,-393176389499150100148522202239183,-962204332446901985641497239878412737161806404727037284283506186256747736167999300946692177905379031709995,469867828415627142861077549536116,1149888122109405780099393914141726296227836442379785714993406235540838298003602338248237105030970548383893,228480,16,12⟩
private def box104257a3 := curve104257a3.asBox
private theorem pass104257a3 : window curve104257a3 box104257a3 qs29 0 13=true := by decide +kernel
private theorem no104257a3 {u v:ℤ} : ¬ Parameters curve104257a3 u v := by
  apply misses (b:=box104257a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104257a3
private def shape104257o1 : Shape 104257:=doubleShape curve104257a2 curve104257a3 137 761 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no104257a2 no104257a3
theorem viaConic104257 : PowerfulEuclid.Cube.Primitive.SquareGoal 104257:=squareGoal (by decide +kernel) (clearNorm 104257 137 (by norm_num) (by decide) (by decide) [shape104257o0,shape104257o1] (by decide +kernel))
private def shape104353o0 : Shape 104353:=badShape 104353 241 16415631 29442896 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape104353o1 : Shape 104353:=badShape 104353 241 16626664 29324241 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic104353 : PowerfulEuclid.Cube.Primitive.SquareGoal 104353:=squareGoal (by decide +kernel) (clearNorm 104353 241 (by norm_num) (by decide) (by decide) [shape104353o0,shape104353o1] (by decide +kernel))
private def curve104369a0 : Chart := ⟨104369,23000560,24654697,72522202383359,3725154699984,327613077316221556,-17552007922858,-901571417569,89007,-7057342817843254693715,9523,-755076293486145072278,228296,13,10⟩
private def box104369a0 := curve104369a0.asBox
private theorem pass104369a0 : window curve104369a0 box104369a0 qs29 0 11=true := by decide +kernel
private theorem no104369a0 {u v:ℤ} : ¬ Parameters curve104369a0 u v := by
  apply misses (b:=box104369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104369a0
private def shape104369o0 : Shape 104369:=primeShape curve104369a0 (by
  constructor
  · change Nat.Prime 104369;norm_num
  · decide +kernel) no104369a0
theorem viaConic104369 : PowerfulEuclid.Cube.Primitive.SquareGoal 104369:=squareGoal (by decide +kernel) (clearNorm 104369 104369 (by norm_num) (by decide) (by decide) [shape104369o0] (by decide +kernel))
private def curve104417a0 : Chart := ⟨104417,33325072,5280977,63520784916872061724387,1911234335039692193792,364772558249982371564266612,-23373277917900776439081,-703262897925109182773,3011566417,-404220534146433955710028383346965178,381330022,-51183139879897064064136875730847501,228218,10,8⟩
private def box104417a0 := curve104417a0.asBox
private theorem pass104417a0 : window curve104417a0 box104417a0 qs29 0 9=true := by decide +kernel
private theorem no104417a0 {u v:ℤ} : ¬ Parameters curve104417a0 u v := by
  apply misses (b:=box104417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104417a0
private def shape104417o0 : Shape 104417:=primeShape curve104417a0 (by
  constructor
  · change Nat.Prime 104417;norm_num
  · decide +kernel) no104417a0
theorem viaConic104417 : PowerfulEuclid.Cube.Primitive.SquareGoal 104417:=squareGoal (by decide +kernel) (clearNorm 104417 104417 (by norm_num) (by decide) (by decide) [shape104417o0] (by decide +kernel))
private def curve104513a0 : Chart := ⟨104513,32366644,9694969,186230879843649615965,205967286281234,1059498598921487645726516,55915182440859800371,61840970729091,21616493,6876440262466604309587638007984,253941434,80781517199210152890538939152635,228060,14,7⟩
private def box104513a0 := curve104513a0.asBox
private theorem pass104513a0 : window curve104513a0 box104513a0 qs29 0 8=true := by decide +kernel
private theorem no104513a0 {u v:ℤ} : ¬ Parameters curve104513a0 u v := by
  apply misses (b:=box104513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104513a0
private def shape104513o0 : Shape 104513:=primeShape curve104513a0 (by
  constructor
  · change Nat.Prime 104513;norm_num
  · decide +kernel) no104513a0
theorem viaConic104513 : PowerfulEuclid.Cube.Primitive.SquareGoal 104513:=squareGoal (by decide +kernel) (clearNorm 104513 104513 (by norm_num) (by decide) (by decide) [shape104513o0] (by decide +kernel))
private def curve104561a0 : Chart := ⟨104561,33805280,607241,10231887918928876237573,4317041120005520,59490557609296317711348280,3829686603901625164044,1615822483277197,-414726547,-9234584016781721446280913552616552,1478778585,32927492064789598082312880867608477,227982,26,3⟩
private def box104561a0 := curve104561a0.asBox
private theorem pass104561a0 : window curve104561a0 box104561a0 qs29 0 4=true := by decide +kernel
private theorem no104561a0 {u v:ℤ} : ¬ Parameters curve104561a0 u v := by
  apply misses (b:=box104561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104561a0
private def shape104561o0 : Shape 104561:=primeShape curve104561a0 (by
  constructor
  · change Nat.Prime 104561;norm_num
  · decide +kernel) no104561a0
theorem viaConic104561 : PowerfulEuclid.Cube.Primitive.SquareGoal 104561:=squareGoal (by decide +kernel) (clearNorm 104561 104561 (by norm_num) (by decide) (by decide) [shape104561o0] (by decide +kernel))
private def curve104593a0 : Chart := ⟨104593,31775104,11599929,5405395327825025,13386525620384,30442241293513623576,2588518920180061,6410497797537,715214,10426451148525382367409511,375461,5473502720411637061145255,227929,11,9⟩
private def box104593a0 := curve104593a0.asBox
private theorem pass104593a0 : window curve104593a0 box104593a0 qs29 0 10=true := by decide +kernel
private theorem no104593a0 {u v:ℤ} : ¬ Parameters curve104593a0 u v := by
  apply misses (b:=box104593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104593a0
private def shape104593o0 : Shape 104593:=primeShape curve104593a0 (by
  constructor
  · change Nat.Prime 104593;norm_num
  · decide +kernel) no104593a0
theorem viaConic104593 : PowerfulEuclid.Cube.Primitive.SquareGoal 104593:=squareGoal (by decide +kernel) (clearNorm 104593 104593 (by norm_num) (by decide) (by decide) [shape104593o0] (by decide +kernel))
private def shape104609o0 : Shape 104609:=badShape 104609 73 4866352 33482225 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape104609o1 : Shape 104609:=badShape 104609 73 14334577 30647360 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic104609 : PowerfulEuclid.Cube.Primitive.SquareGoal 104609:=squareGoal (by decide +kernel) (clearNorm 104609 73 (by norm_num) (by decide) (by decide) [shape104609o0,shape104609o1] (by decide +kernel))
private def ws : Array ℕ:=#[7,5,3,0,13,3,5,7,3,0,0,3,11,0,3,149,5,3,83,0,3,5,0,3,0,0,3,269,7,3,13,5]
private def accepted : List ℕ:=[104257,104353,104369,104417,104513,104561,104593,104609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6513+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6513 {b : ℕ} (lo : 104209≤b) (hi : b<104721) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6513,by omega⟩
  have eq : 16*(6513+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic104257
  · exact viaConic104353
  · exact viaConic104369
  · exact viaConic104417
  · exact viaConic104513
  · exact viaConic104561
  · exact viaConic104593
  · exact viaConic104609
#print axioms conicRange6513
end PrimeQuartic191889.AllSmall
