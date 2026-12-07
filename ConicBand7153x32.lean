import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve114449a0 : Chart := ⟨114449,32944340,20341807,29966587411460900073421642156862625724612579,7364680116760440335319345307343740105702840,137180182477990122920229112653488513243840402930,-448626440957411528690961768971445299196280,-110255805381043140113695713253227678209781,-15551614584825376151,31938494350150684740923169815419911474196429232125426578762850829,-53792251551262336099,110473643291563598195937052288885200081276112079063223185933870570,213044,11,11⟩
private def box114449a0 := curve114449a0.asBox
private theorem pass114449a0 : window curve114449a0 box114449a0 qs29 0 12=true := by decide +kernel
private theorem no114449a0 {u v:ℤ} : ¬ Parameters curve114449a0 u v := by
  apply misses (b:=box114449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114449a0
private def curve114449a1 : Chart := ⟨114449,32944340,20341807,795796031323390589903588872997388044146686516435739396765610928758643,195577265052301272330225503428877302128648842160240208425982458293080,3642972197443187179007384100546771718753277935165876553393533973132483650,-219549057079571931683658996282179040547568100327633182220498549498295,-53957047331623421262816304134692966461808865401182579066172347413693,-168104833557992079737689926396125,168952983410502504127823819429642518282740710558767748360623489373324600837054368791606935782395974139261,225231893912202161288584661812159,-226368270502684772095444768639661845415006576930532590292733538849907914025642183575969187161323639217684,213044,18,7⟩
private def box114449a1 := curve114449a1.asBox
private theorem pass114449a1 : window curve114449a1 box114449a1 qs29 0 8=true := by decide +kernel
private theorem no114449a1 {u v:ℤ} : ¬ Parameters curve114449a1 u v := by
  apply misses (b:=box114449a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114449a1
private def shape114449o0 : Shape 114449:=doubleShape curve114449a0 curve114449a1 193 593 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no114449a0 no114449a1
private def curve114449a2 : Chart := ⟨114449,21219055,32386268,25860709114363716048344139353751303471548160399530236,740874920283201971318180146170902029108493427010821,113745948674523754404582926897471898221724212195191631947,-4469835895534323380378670742656324272206153815120925,-128054853335156342517217386748784245547963032118684,537272513295207544163853,-10562864519345102712913830430148404280435642911537415629460234075895749934862472,2379626644780821082755454,-46783844759303037785638311260846888670090151298699337888615165741002036511767413,213044,29,4⟩
private def box114449a2 := curve114449a2.asBox
private theorem pass114449a2 : window curve114449a2 box114449a2 qs29 0 5=true := by decide +kernel
private theorem no114449a2 {u v:ℤ} : ¬ Parameters curve114449a2 u v := by
  apply misses (b:=box114449a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114449a2
private def curve114449a3 : Chart := ⟨114449,21219055,32386268,86258577671833743214104338914702954783697524392755067473634293475029121895448,2471193522720020345791855529735270577880540382197485385563493105852887062337,379400414165295331019890767151261056084362533014267108713009511327717378878519017,-24159178568630120449636863677142712226069471066878999095614662455525966102377,-692128333255948765076097584187140177473512769931331741202144994535456898951,-280846119664689442074625332632002219,29843248795330320204800795147896203866783000714918420016462921278543247451725212799167309248523640311504621147247916,5496592561787843420416051719095260730,-584078496593950962711637412691669888990679370576950596542139479595670729351229854901042570783763428693966814670778341,213044,20,6⟩
private def box114449a3 := curve114449a3.asBox
private theorem pass114449a3 : window curve114449a3 box114449a3 qs29 0 7=true := by decide +kernel
private theorem no114449a3 {u v:ℤ} : ¬ Parameters curve114449a3 u v := by
  apply misses (b:=box114449a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114449a3
private def shape114449o1 : Shape 114449:=doubleShape curve114449a2 curve114449a3 193 593 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no114449a2 no114449a3
theorem viaConic114449 : PowerfulEuclid.Cube.Primitive.SquareGoal 114449:=squareGoal (by decide +kernel) (clearNorm 114449 193 (by norm_num) (by decide) (by decide) [shape114449o0,shape114449o1] (by decide +kernel))
private def curve114529a0 : Chart := ⟨114529,36717400,12413583,296917441269650807380276958401241071115521625,209866040048104909821314791567739149667071356,269778063676708393195771092418809601487314104740,-46706051949686964888593450784158517116683421,-33012591402672101880642848314237973216879107,66467689940969427847,-2820685508052526576082126093346091861906694027028775413379393389034,25467924298766955446,-1080780828301839089425218534279224251501845392299180851120940467195,212932,34,23⟩
private def box114529a0 := curve114529a0.asBox
private theorem pass114529a0 : window curve114529a0 box114529a0 qs29 0 24=true := by decide +kernel
private theorem no114529a0 {u v:ℤ} : ¬ Parameters curve114529a0 u v := by
  apply misses (b:=box114529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114529a0
private def curve114529a1 : Chart := ⟨114529,36717400,12413583,2060417810412832475269416361627713056073738520539486929176753,1456336564134565181422295975697635271518548049765885339042268,1872087892661300460496193681509654690278989575923857632603371244,-604241015999979343548390662057093380163127111996849850764443,-427087302732193542266070035983034246692033257136047360147491,4158616504480820086124665322,-2283126705865861234344257083088996130393327074856110140970822033161464002704125381132894231,4703563218473296795113836611,-2582308511798071894401264543564118438130102916651240994091586692919925265668952418933501370,212932,37,21⟩
private def box114529a1 := curve114529a1.asBox
private theorem pass114529a1 : window curve114529a1 box114529a1 qs29 0 22=true := by decide +kernel
private theorem no114529a1 {u v:ℤ} : ¬ Parameters curve114529a1 u v := by
  apply misses (b:=box114529a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114529a1
private def shape114529o0 : Shape 114529:=doubleShape curve114529a0 curve114529a1 17 6737 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no114529a0 no114529a1
private def shape114529o1 : Shape 114529:=badShape 114529 17 16049808 35279855 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic114529 : PowerfulEuclid.Cube.Primitive.SquareGoal 114529:=squareGoal (by decide +kernel) (clearNorm 114529 17 (by norm_num) (by decide) (by decide) [shape114529o0,shape114529o1] (by decide +kernel))
private def curve114577a0 : Chart := ⟨114577,36238608,13817287,246861208,1536507,1482507955824,-98182995,-611108,123,-72524638052236,-130,76652056477973,212865,15,6⟩
private def box114577a0 := curve114577a0.asBox
private theorem pass114577a0 : window curve114577a0 box114577a0 qs29 0 7=true := by decide +kernel
private theorem no114577a0 {u v:ℤ} : ¬ Parameters curve114577a0 u v := by
  apply misses (b:=box114577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114577a0
private def shape114577o0 : Shape 114577:=primeShape curve114577a0 (by
  constructor
  · change Nat.Prime 114577;norm_num
  · decide +kernel) no114577a0
theorem viaConic114577 : PowerfulEuclid.Cube.Primitive.SquareGoal 114577:=squareGoal (by decide +kernel) (clearNorm 114577 114577 (by norm_num) (by decide) (by decide) [shape114577o0] (by decide +kernel))
private def curve114593a0 : Chart := ⟨114593,10869856,37237489,1941239544673,42290580136,5901570572388292,-377145854201,-8216253895,-283,324477247156171749,68523,-78565916632093133416,212843,73,2⟩
private def box114593a0 := curve114593a0.asBox
private theorem pass114593a0 : window curve114593a0 box114593a0 qs29 0 3=true := by decide +kernel
private theorem no114593a0 {u v:ℤ} : ¬ Parameters curve114593a0 u v := by
  apply misses (b:=box114593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114593a0
private def shape114593o0 : Shape 114593:=primeShape curve114593a0 (by
  constructor
  · change Nat.Prime 114593;norm_num
  · decide +kernel) no114593a0
theorem viaConic114593 : PowerfulEuclid.Cube.Primitive.SquareGoal 114593:=squareGoal (by decide +kernel) (clearNorm 114593 114593 (by norm_num) (by decide) (by decide) [shape114593o0] (by decide +kernel))
private def curve114641a0 : Chart := ⟨114641,29294489,25465840,2661177676117509,14167632095344,14336440555850512295,1050946620504110,5595051095149,-38390,-217353299232522379726527,2957323,16743524640432945599895598,212776,54,2⟩
private def box114641a0 := curve114641a0.asBox
private theorem pass114641a0 : window curve114641a0 box114641a0 qs29 0 3=true := by decide +kernel
private theorem no114641a0 {u v:ℤ} : ¬ Parameters curve114641a0 u v := by
  apply misses (b:=box114641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114641a0
private def shape114641o0 : Shape 114641:=primeShape curve114641a0 (by
  constructor
  · change Nat.Prime 114641;norm_num
  · decide +kernel) no114641a0
theorem viaConic114641 : PowerfulEuclid.Cube.Primitive.SquareGoal 114641:=squareGoal (by decide +kernel) (clearNorm 114641 114641 (by norm_num) (by decide) (by decide) [shape114641o0] (by decide +kernel))
private def curve114689a0 : Chart := ⟨114689,33789287,19153420,2422832406965706697,10946311452501733,14047315627281887401780,-25714180786475340,-116176187352227,-15663225,2335198731800724760666673222,-11749508,1751710530933602114586948879,212709,10,9⟩
private def box114689a0 := curve114689a0.asBox
private theorem pass114689a0 : window curve114689a0 box114689a0 qs29 0 10=true := by decide +kernel
private theorem no114689a0 {u v:ℤ} : ¬ Parameters curve114689a0 u v := by
  apply misses (b:=box114689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114689a0
private def shape114689o0 : Shape 114689:=primeShape curve114689a0 (by
  constructor
  · change Nat.Prime 114689;norm_num
  · decide +kernel) no114689a0
theorem viaConic114689 : PowerfulEuclid.Cube.Primitive.SquareGoal 114689:=squareGoal (by decide +kernel) (clearNorm 114689 114689 (by norm_num) (by decide) (by decide) [shape114689o0] (by decide +kernel))
private def curve114721a0 : Chart := ⟨114721,20939840,32731569,13785410016611847522691,3150950860395499880648,30461817457378316715124236,-370397211294792742990,-84662219709898006309,-662050869,541870105098727784984593869431089,-585068210,478861953495335625695253354867239,212665,17,14⟩
private def box114721a0 := curve114721a0.asBox
private theorem pass114721a0 : window curve114721a0 box114721a0 qs29 0 15=true := by decide +kernel
private theorem no114721a0 {u v:ℤ} : ¬ Parameters curve114721a0 u v := by
  apply misses (b:=box114721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114721a0
private def curve114721a1 : Chart := ⟨114721,20939840,32731569,1182434376491567231157622215943299259,270270560976267104066026898133134920,2612844742417410610474880923206967633020,271615839699351225829179949879267048,62083585207831644267364076982883379,6540016683870619,3925278776610815754547351517084242778116602840584937623,-6594707537637353,-3958103898922007339773236358052547643545548097514855722,212665,16,16⟩
private def box114721a1 := curve114721a1.asBox
private theorem pass114721a1 : window curve114721a1 box114721a1 qs29 0 17=true := by decide +kernel
private theorem no114721a1 {u v:ℤ} : ¬ Parameters curve114721a1 u v := by
  apply misses (b:=box114721a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114721a1
private def shape114721o0 : Shape 114721:=doubleShape curve114721a0 curve114721a1 89 1289 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no114721a0 no114721a1
private def shape114721o1 : Shape 114721:=badShape 114721 89 27303120 27647281 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic114721 : PowerfulEuclid.Cube.Primitive.SquareGoal 114721:=squareGoal (by decide +kernel) (clearNorm 114721 89 (by norm_num) (by decide) (by decide) [shape114721o0,shape114721o1] (by decide +kernel))
private def curve114769a0 : Chart := ⟨114769,38647260,4256497,98123782,61631955,416919809340,24826779,15593803,46,4852398519367,-31,-3270094654356,212598,28,5⟩
private def box114769a0 := curve114769a0.asBox
private theorem pass114769a0 : window curve114769a0 box114769a0 qs29 0 6=true := by decide +kernel
private theorem no114769a0 {u v:ℤ} : ¬ Parameters curve114769a0 u v := by
  apply misses (b:=box114769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114769a0
private def shape114769o0 : Shape 114769:=primeShape curve114769a0 (by
  constructor
  · change Nat.Prime 114769;norm_num
  · decide +kernel) no114769a0
theorem viaConic114769 : PowerfulEuclid.Cube.Primitive.SquareGoal 114769:=squareGoal (by decide +kernel) (clearNorm 114769 114769 (by norm_num) (by decide) (by decide) [shape114769o0] (by decide +kernel))
private def curve114833a0 : Chart := ⟨114833,24814361,29975096,999002103224050112965,271257868192301456048,2587134813455841035964071,192550042021858489943,52282886843405784221,43363333,21623148497007350387902790125534,233293345,116331847515009219000321987316307,212509,15,15⟩
private def box114833a0 := curve114833a0.asBox
private theorem pass114833a0 : window curve114833a0 box114833a0 qs29 0 16=true := by decide +kernel
private theorem no114833a0 {u v:ℤ} : ¬ Parameters curve114833a0 u v := by
  apply misses (b:=box114833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114833a0
private def shape114833o0 : Shape 114833:=primeShape curve114833a0 (by
  constructor
  · change Nat.Prime 114833;norm_num
  · decide +kernel) no114833a0
theorem viaConic114833 : PowerfulEuclid.Cube.Primitive.SquareGoal 114833:=squareGoal (by decide +kernel) (clearNorm 114833 114833 (by norm_num) (by decide) (by decide) [shape114833o0] (by decide +kernel))
private def curve114913a0 : Chart := ⟨114913,38353096,6816591,248443699503287,178434183537250,736092017360838882,75292527846465,54075674929973,4621,1030841673194644772963,208839,46587306684331620805198,212398,24,10⟩
private def box114913a0 := curve114913a0.asBox
private theorem pass114913a0 : window curve114913a0 box114913a0 qs29 0 11=true := by decide +kernel
private theorem no114913a0 {u v:ℤ} : ¬ Parameters curve114913a0 u v := by
  apply misses (b:=box114913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114913a0
private def shape114913o0 : Shape 114913:=primeShape curve114913a0 (by
  constructor
  · change Nat.Prime 114913;norm_num
  · decide +kernel) no114913a0
theorem viaConic114913 : PowerfulEuclid.Cube.Primitive.SquareGoal 114913:=squareGoal (by decide +kernel) (clearNorm 114913 114913 (by norm_num) (by decide) (by decide) [shape114913o0] (by decide +kernel))
private def shape114929o0 : Shape 114929:=badShape 114929 281 8330465 38061308 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape114929o1 : Shape 114929:=badShape 114929 281 17366492 34877855 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic114929 : PowerfulEuclid.Cube.Primitive.SquareGoal 114929:=squareGoal (by decide +kernel) (clearNorm 114929 281 (by norm_num) (by decide) (by decide) [shape114929o0,shape114929o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,239,61,3,0,5,3,0,0,3,5,0,3,13,0,3,0,7,3,0,5,3,19,0,3,5,13,3,0,0,3]
private def accepted : List ℕ:=[114449,114529,114577,114593,114641,114689,114721,114769,114833,114913,114929]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7153+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7153 {b : ℕ} (lo : 114449≤b) (hi : b<114961) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7153,by omega⟩
  have eq : 16*(7153+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic114449
  · exact viaConic114529
  · exact viaConic114577
  · exact viaConic114593
  · exact viaConic114641
  · exact viaConic114689
  · exact viaConic114721
  · exact viaConic114769
  · exact viaConic114833
  · exact viaConic114913
  · exact viaConic114929
#print axioms conicRange7153
end PrimeQuartic191889.AllSmall
