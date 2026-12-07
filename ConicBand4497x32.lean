import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve72001a0 : Chart := ⟨72001,17600300,7968249,616191181034546749972622330339393198,247465688072349531869114632381040575,1781785757001730305893578529070377053920,-14647198203233339998204883539089865,-5882393473417794117739912007279613,-4520520884080747,191462199164868922383606929060496624942684027428313547,9731821686016805,-412181699778617272005767009859656586036191151595214722,301595,18,17⟩
private def box72001a0 := curve72001a0.asBox
private theorem pass72001a0 : window curve72001a0 box72001a0 qs29 0 18=true := by decide +kernel
private theorem no72001a0 {u v:ℤ} : ¬ Parameters curve72001a0 u v := by
  apply misses (b:=box72001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72001a0
private def curve72001a1 : Chart := ⟨72001,17600300,7968249,875594671096692456827354994257022243892239485981656076709,351643523024186064513623207154907685095612329046510809350,2531879977975944758871022273053090903753509144309699424418760,-372406708959680820324722135035947403992331645578388327673,-149560534639164684642132404090393930329081322760443963761,-338331653147816567138824614,364334360534518126953091390402012905323529954965002525271634522585452260431408209151089,-106634195903506811219844563,114829638947920026418108001740077538903028631292288401319946822134280267482375737363979,301595,20,16⟩
private def box72001a1 := curve72001a1.asBox
private theorem pass72001a1 : window curve72001a1 box72001a1 qs29 0 17=true := by decide +kernel
private theorem no72001a1 {u v:ℤ} : ¬ Parameters curve72001a1 u v := by
  apply misses (b:=box72001a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72001a1
private def shape72001o0 : Shape 72001:=doubleShape curve72001a0 curve72001a1 89 809 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72001a0 no72001a1
private def curve72001a2 : Chart := ⟨72001,11462201,15552540,39357049080922825435838402897232179009145675,10150995752963479120513425501243935543194708,64394889231354683443522726880149339636656436831,10451562925253040024580401010138056656535278,2695673922298712365952402437707294270503339,32371950446307611760,553578199322081841467319266176486564307953063591318540547697866711,-49545531806220557689,-847255908390002715924926281708671338741420808979274955741074224438,301595,24,20⟩
private def box72001a2 := curve72001a2.asBox
private theorem pass72001a2 : window curve72001a2 box72001a2 qs29 0 21=true := by decide +kernel
private theorem no72001a2 {u v:ℤ} : ¬ Parameters curve72001a2 u v := by
  apply misses (b:=box72001a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72001a2
private def curve72001a3 : Chart := ⟨72001,11462201,15552540,3230795515823986650572531723414870251121659941554472454306135791,833288885363070787512001551614682559714661142965022271938729344,5286136136448747456951743590359073132102001170221252159502359458395,-29949022983055798740704200295645815380855077433956263992258584,-7724471529390090280026245455314004203390637636996661889551345,189041239666172586110896446409,-9263350306307785559118153529951781531515458300431974264961265800871361893631225527975075746564,-716451477975422349677757548927,35107371437460404499610635467103168133038199122834386326108418516077513910556224221575716426403,301595,36,13⟩
private def box72001a3 := curve72001a3.asBox
private theorem pass72001a3 : window curve72001a3 box72001a3 qs29 0 14=true := by decide +kernel
private theorem no72001a3 {u v:ℤ} : ¬ Parameters curve72001a3 u v := by
  apply misses (b:=box72001a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72001a3
private def shape72001o1 : Shape 72001:=doubleShape curve72001a2 curve72001a3 89 809 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72001a2 no72001a3
theorem viaConic72001 : PowerfulEuclid.Cube.Primitive.SquareGoal 72001:=squareGoal (by decide +kernel) (clearNorm 72001 89 (by norm_num) (by decide) (by decide) [shape72001o0,shape72001o1] (by decide +kernel))
private def curve72097a0 : Chart := ⟨72097,16498152,10127663,18914754211446605024199229127719000563685668491,4880024225574615573174681433478439974179842564,60332041593503203173364522872389006961388059552864,-6153123981762814959071505863290597295304497254,-1587511725412485475279139858737236333557424805,-285576372314708997412,5604866308873571828091086433765608035080512725482586597050199435282151,1502652846823799912941,-29491824715156524052364997828028912627435009444885949538879662660219391,301293,17,17⟩
private def box72097a0 := curve72097a0.asBox
private theorem pass72097a0 : window curve72097a0 box72097a0 qs29 0 18=true := by decide +kernel
private theorem no72097a0 {u v:ℤ} : ¬ Parameters curve72097a0 u v := by
  apply misses (b:=box72097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72097a0
private def curve72097a1 : Chart := ⟨72097,16498152,10127663,2959321403984139588891610314171710587320976652757186861679919491,763507681750991407448826067175365669337390061846663637047878148,9439292737039715114136257740670423459669447336904894459694017484056,1458513267735124799589834436061919798458485452446939624956407179,376297783117536775413743428914981559541721335959774633670958223,-231600877063148718232121688694,-1077451930125678817545937554797140894135304536122669568482128966425295241166422375127233526200689,859673802386675817530525134927,3999368264082394960994645733245752663313857506045320399619352251787915844695092101645658367008733,301293,25,10⟩
private def box72097a1 := curve72097a1.asBox
private theorem pass72097a1 : window curve72097a1 box72097a1 qs29 0 11=true := by decide +kernel
private theorem no72097a1 {u v:ℤ} : ¬ Parameters curve72097a1 u v := by
  apply misses (b:=box72097a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72097a1
private def shape72097o0 : Shape 72097:=doubleShape curve72097a0 curve72097a1 17 4241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72097a0 no72097a1
private def curve72097a2 : Chart := ⟨72097,15393807,11738368,2124984936046212653538481402565008817584,672309276273713013154602944701117300137,5386437286812877291442299263054509467402689,-745076501457270463348111235437298650441,-235729597403787851689846359449344748249,-122763989869571688,231855612601215852167652068833448511691012593617522275545047,500206506227888233,-944704436959055531535732977311951538905200542328178275446654,301293,77,4⟩
private def box72097a2 := curve72097a2.asBox
private theorem pass72097a2 : window curve72097a2 box72097a2 qs29 0 5=true := by decide +kernel
private theorem no72097a2 {u v:ℤ} : ¬ Parameters curve72097a2 u v := by
  apply misses (b:=box72097a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72097a2
private def curve72097a3 : Chart := ⟨72097,15393807,11738368,21271952988661242679317563010836692391725104130553923712,6730085959842908660396990730675777946651612003813005417,53920401520134405375034623241650045681649990446103520419071,-6765043236233421962880041763632864912968337740276319577,-2140345201316195158521361771967974509579355332297765859,-14225674547248723128035723,243943470637317710475981418299930742127297502167376441054829819704090059511752451626,67920831198715149662724685,-1164714069350787493232885438772083863147934295812209148684240157560473962654625309257,301293,24,14⟩
private def box72097a3 := curve72097a3.asBox
private theorem pass72097a3 : window curve72097a3 box72097a3 qs29 0 15=true := by decide +kernel
private theorem no72097a3 {u v:ℤ} : ¬ Parameters curve72097a3 u v := by
  apply misses (b:=box72097a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72097a3
private def shape72097o1 : Shape 72097:=doubleShape curve72097a2 curve72097a3 17 4241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72097a2 no72097a3
theorem viaConic72097 : PowerfulEuclid.Cube.Primitive.SquareGoal 72097:=squareGoal (by decide +kernel) (clearNorm 72097 17 (by norm_num) (by decide) (by decide) [shape72097o0,shape72097o1] (by decide +kernel))
private def curve72161a0 : Chart := ⟨72161,17070505,9184516,3075322634325773,88949471289119,12501451398362562484,-1246829029566002,-36062812314369,-175656,890306709535841799942547,1723099,-8733471107701982680006392,301093,51,3⟩
private def box72161a0 := curve72161a0.asBox
private theorem pass72161a0 : window curve72161a0 box72161a0 qs29 0 4=true := by decide +kernel
private theorem no72161a0 {u v:ℤ} : ¬ Parameters curve72161a0 u v := by
  apply misses (b:=box72161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72161a0
private def shape72161o0 : Shape 72161:=primeShape curve72161a0 (by
  constructor
  · change Nat.Prime 72161;norm_num
  · decide +kernel) no72161a0
theorem viaConic72161 : PowerfulEuclid.Cube.Primitive.SquareGoal 72161:=squareGoal (by decide +kernel) (clearNorm 72161 72161 (by norm_num) (by decide) (by decide) [shape72161o0] (by decide +kernel))
private def curve72337a0 : Chart := ⟨72337,19407663,1362428,277272492804769877349849,3209378737275278408819,1220424983564596499042902428,-97221889192913419379009,-1125325706914486400130,1472335651,-630050247873003750950177731441456446,7672750319,-3283366966676553430540528792795041323,300543,12,12⟩
private def box72337a0 := curve72337a0.asBox
private theorem pass72337a0 : window curve72337a0 box72337a0 qs29 0 13=true := by decide +kernel
private theorem no72337a0 {u v:ℤ} : ¬ Parameters curve72337a0 u v := by
  apply misses (b:=box72337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72337a0
private def shape72337o0 : Shape 72337:=primeShape curve72337a0 (by
  constructor
  · change Nat.Prime 72337;norm_num
  · decide +kernel) no72337a0
theorem viaConic72337 : PowerfulEuclid.Cube.Primitive.SquareGoal 72337:=squareGoal (by decide +kernel) (clearNorm 72337 72337 (by norm_num) (by decide) (by decide) [shape72337o0] (by decide +kernel))
private def curve72353a0 : Chart := ⟨72353,18823516,4943689,861287953408845781,189102908114268822,3417615863248783196356,330720059575483546,72612329929756873,10566971,13867108927849672583848696316,-6287400,-8250998386667478448051981331,300494,18,11⟩
private def box72353a0 := curve72353a0.asBox
private theorem pass72353a0 : window curve72353a0 box72353a0 qs29 0 12=true := by decide +kernel
private theorem no72353a0 {u v:ℤ} : ¬ Parameters curve72353a0 u v := by
  apply misses (b:=box72353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72353a0
private def shape72353o0 : Shape 72353:=primeShape curve72353a0 (by
  constructor
  · change Nat.Prime 72353;norm_num
  · decide +kernel) no72353a0
theorem viaConic72353 : PowerfulEuclid.Cube.Primitive.SquareGoal 72353:=squareGoal (by decide +kernel) (clearNorm 72353 72353 (by norm_num) (by decide) (by decide) [shape72353o0] (by decide +kernel))
private def curve72433a0 : Chart := ⟨72433,19376929,2134764,26986741606570963227076598620918945264027,17998645906141131299877856995886673029620,75900695345922285723064207597154367600666589,-12730051034253084237378521422163319905869,-8490231398548609911383581613382456041177,-1618938310392868563,57963653127600039354830104794873140409378794959040110075935478,1234267361166014956,-44191087906236427846611582637302856022963441449823891155621309,300245,24,15⟩
private def box72433a0 := curve72433a0.asBox
private theorem pass72433a0 : window curve72433a0 box72433a0 qs29 0 16=true := by decide +kernel
private theorem no72433a0 {u v:ℤ} : ¬ Parameters curve72433a0 u v := by
  apply misses (b:=box72433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72433a0
private def curve72433a1 : Chart := ⟨72433,19376929,2134764,43250249480397618523029805711141936800446328428981633589801763,28845495210151537482964045778928666921371724903737521731070935,121642103270722177235882792052215295835584792709001165749224791056,5504201694742732356129823290229244990822731713065417715812491,3670994399543745842466879288652028672613285688457963697518122,61437222954006329694837568331,951089134700645856953174556991497388058644692241818771375759405726668932399372894227216810836,25473104160486065413448091349,394340620054934552195904375320503427166646698285337174708326305097548876136357935215521628815,300245,25,14⟩
private def box72433a1 := curve72433a1.asBox
private theorem pass72433a1 : window curve72433a1 box72433a1 qs29 0 15=true := by decide +kernel
private theorem no72433a1 {u v:ℤ} : ¬ Parameters curve72433a1 u v := by
  apply misses (b:=box72433a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72433a1
private def shape72433o0 : Shape 72433:=doubleShape curve72433a0 curve72433a1 113 641 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72433a0 no72433a1
private def shape72433o1 : Shape 72433:=badShape 72433 113 9501921 17021636 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic72433 : PowerfulEuclid.Cube.Primitive.SquareGoal 72433:=squareGoal (by decide +kernel) (clearNorm 72433 113 (by norm_num) (by decide) (by decide) [shape72433o0,shape72433o1] (by decide +kernel))
private def ws : Array ℕ:=#[7,79,3,0,11,3,109,5,3,0,37,3,5,0,3,11,163,3,13,19,3,7,5,3,0,0,3,5,7,3,0,13]
private def accepted : List ℕ:=[72001,72097,72161,72337,72353,72433]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4497+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4497 {b : ℕ} (lo : 71953≤b) (hi : b<72465) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4497,by omega⟩
  have eq : 16*(4497+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic72001
  · exact viaConic72097
  · exact viaConic72161
  · exact viaConic72337
  · exact viaConic72353
  · exact viaConic72433
#print axioms conicRange4497
end PrimeQuartic191889.AllSmall
