import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve131441a0 : Chart := ⟨131441,47169164,6778015,674164985,47169164,4571901543734,-174763169,-12227619,-14,16592377650621,485,-574807368610799,192034,12,5⟩
private def box131441a0 := curve131441a0.asBox
private theorem pass131441a0 : window curve131441a0 box131441a0 qs29 0 6=true := by decide +kernel
private theorem no131441a0 {u v:ℤ} : ¬ Parameters curve131441a0 u v := by
  apply misses (b:=box131441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131441a0
private def shape131441o0 : Shape 131441:=primeShape curve131441a0 (by
  constructor
  · change Nat.Prime 131441;norm_num
  · decide +kernel) no131441a0
theorem viaConic131441 : PowerfulEuclid.Cube.Primitive.SquareGoal 131441:=squareGoal (by decide +kernel) (clearNorm 131441 131441 (by norm_num) (by decide) (by decide) [shape131441o0] (by decide +kernel))
private def shape131473o0 : Shape 131473:=badShape 131473 73 12350151 46043504 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape131473o1 : Shape 131473:=badShape 131473 73 31680441 35621344 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic131473 : PowerfulEuclid.Cube.Primitive.SquareGoal 131473:=squareGoal (by decide +kernel) (clearNorm 131473 73 (by norm_num) (by decide) (by decide) [shape131473o0,shape131473o1] (by decide +kernel))
private def curve131489a0 : Chart := ⟨131489,45056905,15596012,6286790203855190315315,170444717121234935808,41786172483687674778143065,2979546207562200463923,80780158718540460539,-424365937,-8404159119109848042588922936749539,-941898697,-18653397536169906283459567634331132,191982,9,8⟩
private def box131489a0 := curve131489a0.asBox
private theorem pass131489a0 : window curve131489a0 box131489a0 qs29 0 9=true := by decide +kernel
private theorem no131489a0 {u v:ℤ} : ¬ Parameters curve131489a0 u v := by
  apply misses (b:=box131489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131489a0
private def shape131489o0 : Shape 131489:=primeShape curve131489a0 (by
  constructor
  · change Nat.Prime 131489;norm_num
  · decide +kernel) no131489a0
theorem viaConic131489 : PowerfulEuclid.Cube.Primitive.SquareGoal 131489:=squareGoal (by decide +kernel) (clearNorm 131489 131489 (by norm_num) (by decide) (by decide) [shape131489o0] (by decide +kernel))
private def curve131569a0 : Chart := ⟨131569,47694295,1663272,17791915471071941677306796262501829973933491781131,7560612984572560177953229705567860078621115630605,109196678640662676464475671154809598916895833612459120,3245601817809062634361060664890938830528773632801,1379207274583632786409514572824519658708899969226,5008434012238990110645,99766311597356655665980531344620243120697308743246570243167073340520209971,-50387568971294241272071,-1003703332087260385112854793375975866483781554695835423666388204249279468372,191894,10,9⟩
private def box131569a0 := curve131569a0.asBox
private theorem pass131569a0 : window curve131569a0 box131569a0 qs29 0 10=true := by decide +kernel
private theorem no131569a0 {u v:ℤ} : ¬ Parameters curve131569a0 u v := by
  apply misses (b:=box131569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131569a0
private def curve131569a1 : Chart := ⟨131569,47694295,1663272,1327341988320473689520784078569245134347616418199208630543263875860592,564049390193997654640224736614344972817259582217698226699999236848885,8146471737718867999679049848921931669549643810234186932616262911308748495,62028380975523033413946512099140678854526850663309288175667515418707,26358746104487314495487282805482640342343948063702727936067547474513,-63879339141329893274431887692915,-24318544740567937788804521822627592492773092729422035391103070991839953580004376620365948803735691829778,-924815208077935534050641727701133,-352072521674692818640945191089703139396466302727824034348712808514971497251072292602340480091230410730665,191894,22,3⟩
private def box131569a1 := curve131569a1.asBox
private theorem pass131569a1 : window curve131569a1 box131569a1 qs29 0 4=true := by decide +kernel
private theorem no131569a1 {u v:ℤ} : ¬ Parameters curve131569a1 u v := by
  apply misses (b:=box131569a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131569a1
private def shape131569o0 : Shape 131569:=doubleShape curve131569a0 curve131569a1 41 3209 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no131569a0 no131569a1
private def shape131569o1 : Shape 131569:=badShape 131569 41 28080585 38587472 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic131569 : PowerfulEuclid.Cube.Primitive.SquareGoal 131569:=squareGoal (by decide +kernel) (clearNorm 131569 41 (by norm_num) (by decide) (by decide) [shape131569o0,shape131569o1] (by decide +kernel))
private def curve131617a0 : Chart := ⟨131617,45642313,14028012,2131594548933493,532371938832,14399753924154511999,-533701455987391,-133293491027,-128377,462845536337720460074299,-857485,3091543693391730829563008,191842,33,2⟩
private def box131617a0 := curve131617a0.asBox
private theorem pass131617a0 : window curve131617a0 box131617a0 qs29 0 3=true := by decide +kernel
private theorem no131617a0 {u v:ℤ} : ¬ Parameters curve131617a0 u v := by
  apply misses (b:=box131617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131617a0
private def shape131617o0 : Shape 131617:=primeShape curve131617a0 (by
  constructor
  · change Nat.Prime 131617;norm_num
  · decide +kernel) no131617a0
theorem viaConic131617 : PowerfulEuclid.Cube.Primitive.SquareGoal 131617:=squareGoal (by decide +kernel) (clearNorm 131617 131617 (by norm_num) (by decide) (by decide) [shape131617o0] (by decide +kernel))
private def curve131713a0 : Chart := ⟨131713,36328409,31068396,73419362665,174120869,441621228759984,-10403877824,-24673767,-107,6696044832928655,28410,-1777893772929935407,191737,94,0⟩
private def box131713a0 := curve131713a0.asBox
private theorem pass131713a0 : window curve131713a0 box131713a0 qs29 0 1=true := by decide +kernel
private theorem no131713a0 {u v:ℤ} : ¬ Parameters curve131713a0 u v := by
  apply misses (b:=box131713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131713a0
private def shape131713o0 : Shape 131713:=primeShape curve131713a0 (by
  constructor
  · change Nat.Prime 131713;norm_num
  · decide +kernel) no131713a0
theorem viaConic131713 : PowerfulEuclid.Cube.Primitive.SquareGoal 131713:=squareGoal (by decide +kernel) (clearNorm 131713 131713 (by norm_num) (by decide) (by decide) [shape131713o0] (by decide +kernel))
private def curve131777a0 : Chart := ⟨131777,26636857,39734228,289425095532445265059,361953598649270576,1490958778546617675668191,-108321212585286079552,-135465974825606389,66285802,-36988224025400410090185931541147,236070477,-131729984787076045726742596817459,191667,16,6⟩
private def box131777a0 := curve131777a0.asBox
private theorem pass131777a0 : window curve131777a0 box131777a0 qs29 0 7=true := by decide +kernel
private theorem no131777a0 {u v:ℤ} : ¬ Parameters curve131777a0 u v := by
  apply misses (b:=box131777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131777a0
private def shape131777o0 : Shape 131777:=primeShape curve131777a0 (by
  constructor
  · change Nat.Prime 131777;norm_num
  · decide +kernel) no131777a0
theorem viaConic131777 : PowerfulEuclid.Cube.Primitive.SquareGoal 131777:=squareGoal (by decide +kernel) (clearNorm 131777 131777 (by norm_num) (by decide) (by decide) [shape131777o0] (by decide +kernel))
private def curve131809a0 : Chart := ⟨131809,8541873,47085400,69108692549631998672266519215985940246061204589643,927935872942597258798830354237048028267285220736,186412718384359081251696062218264869769950390210160563,21389795672581824947377439261065859085652497634123,287204951898727489307263886922320580409551039203,47395795401492884448293,2734571699573984586205633527576429352795312748779782992375159058235154840164,-22449301844765531279871,-1295246233971974092014093665852107114275235156364312736056515931935019568665,191632,16,9⟩
private def box131809a0 := curve131809a0.asBox
private theorem pass131809a0 : window curve131809a0 box131809a0 qs29 0 10=true := by decide +kernel
private theorem no131809a0 {u v:ℤ} : ¬ Parameters curve131809a0 u v := by
  apply misses (b:=box131809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131809a0
private def curve131809a1 : Chart := ⟨131809,8541873,47085400,13883385880964774851483357903741717509182018401271776367510829860071103491,186414925844528303875743495777056412488129543094812071758992737691069568,37448830342015422942077860621071669288236487378309766517629230315912395708331,3668953192020027084717331080316748185196453408180119633931393400499263880,49263748993334926856701349795993872912503559068340816683123738806663851,-16220699580933643534986521259156061,-160529412011042288280400242576960046072211197266414877710252315756460187061122401551656997517678224436392625750,-19845968225864823125368483914394968,-196407164450088031951529955953533264850210473672581303507215861188312517961304877213094473122908392019021177541,191632,17,9⟩
private def box131809a1 := curve131809a1.asBox
private theorem pass131809a1 : window curve131809a1 box131809a1 qs29 0 10=true := by decide +kernel
private theorem no131809a1 {u v:ℤ} : ¬ Parameters curve131809a1 u v := by
  apply misses (b:=box131809a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131809a1
private def shape131809o0 : Shape 131809:=doubleShape curve131809a0 curve131809a1 89 1481 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no131809a0 no131809a1
private def curve131809a2 : Chart := ⟨131809,44270280,18169777,1685019628863117684946682938785996856293438473,731480140793416731991257383100033197066666172,7564270904001675300273651126811229324107538153124,84031892991182164463893083739774446410445801,36478899036802006594552266482292593236746101,-43033756775728907601,-16233625308819796487992212140906451510681980673671068461479043519557,401173403827551873724,151334654688418653228430728048127286329520614349863197097826833715869,191632,11,11⟩
private def box131809a2 := curve131809a2.asBox
private theorem pass131809a2 : window curve131809a2 box131809a2 qs29 0 12=true := by decide +kernel
private theorem no131809a2 {u v:ℤ} : ¬ Parameters curve131809a2 u v := by
  apply misses (b:=box131809a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131809a2
private def curve131809a3 : Chart := ⟨131809,44270280,18169777,38594336969522299822039141777501903596914981431138458502578299127596,16754102181790094799942471230447874964796518624930683658508834294559,173254967002826313164194839079779566927197083402109180543185359135431212,1758051458797178679269621864890203425574085113868197967380923370497,763183826808403474239242019695928433688746967931724575841721837144,17581192773373986159762332781877,138752887119003242890452410878807546646987859354969784247011530236881063002717673503521269697275965496,-84117945951786242492514122051635,-663868942783381339457186101314906701834284088141188689321524742583877933615571699884939326342930562667,191632,35,3⟩
private def box131809a3 := curve131809a3.asBox
private theorem pass131809a3 : window curve131809a3 box131809a3 qs29 0 4=true := by decide +kernel
private theorem no131809a3 {u v:ℤ} : ¬ Parameters curve131809a3 u v := by
  apply misses (b:=box131809a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131809a3
private def shape131809o1 : Shape 131809:=doubleShape curve131809a2 curve131809a3 89 1481 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no131809a2 no131809a3
theorem viaConic131809 : PowerfulEuclid.Cube.Primitive.SquareGoal 131809:=squareGoal (by decide +kernel) (clearNorm 131809 89 (by norm_num) (by decide) (by decide) [shape131809o0,shape131809o1] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,79,59,3,5,0,3,0,0,3,13,7,3,0,5,3,0,139,3,5,11,3,0,13,3,7,0,3,0,5,3]
private def accepted : List ℕ:=[131441,131473,131489,131569,131617,131713,131777,131809]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8209+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8209 {b : ℕ} (lo : 131345≤b) (hi : b<131857) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8209,by omega⟩
  have eq : 16*(8209+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic131441
  · exact viaConic131473
  · exact viaConic131489
  · exact viaConic131569
  · exact viaConic131617
  · exact viaConic131713
  · exact viaConic131777
  · exact viaConic131809
#print axioms conicRange8209
end PrimeQuartic191889.AllSmall
