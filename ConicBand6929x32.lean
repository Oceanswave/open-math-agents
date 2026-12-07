import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve110881a0 : Chart := ⟨110881,21102796,30297015,767882612850194420387,80939783375590496500,2922126923950289197324182,17116540902432174668,1804193882760271323,175479611,11430017808468088997829457659698,152878391,9957867593289499717622293905229,218165,19,8⟩
private def box110881a0 := curve110881a0.asBox
private theorem pass110881a0 : window curve110881a0 box110881a0 qs29 0 9=true := by decide +kernel
private theorem no110881a0 {u v:ℤ} : ¬ Parameters curve110881a0 u v := by
  apply misses (b:=box110881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110881a0
private def shape110881o0 : Shape 110881:=primeShape curve110881a0 (by
  constructor
  · change Nat.Prime 110881;norm_num
  · decide +kernel) no110881a0
theorem viaConic110881 : PowerfulEuclid.Cube.Primitive.SquareGoal 110881:=squareGoal (by decide +kernel) (clearNorm 110881 110881 (by norm_num) (by decide) (by decide) [shape110881o0] (by decide +kernel))
private def curve110977a0 : Chart := ⟨110977,23642047,28422432,30633176509899178001862991,668473647931682851881991,144951344724782826468114654996,6535769230918758055812523,142622803039053522907634,47248872301,1461229301467262861695466861573460591680,13312685497,411711119907997465566431329476337239259,218023,15,8⟩
private def box110977a0 := curve110977a0.asBox
private theorem pass110977a0 : window curve110977a0 box110977a0 qs29 0 9=true := by decide +kernel
private theorem no110977a0 {u v:ℤ} : ¬ Parameters curve110977a0 u v := by
  apply misses (b:=box110977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110977a0
private def shape110977o0 : Shape 110977:=primeShape curve110977a0 (by
  constructor
  · change Nat.Prime 110977;norm_num
  · decide +kernel) no110977a0
theorem viaConic110977 : PowerfulEuclid.Cube.Primitive.SquareGoal 110977:=squareGoal (by decide +kernel) (clearNorm 110977 110977 (by norm_num) (by decide) (by decide) [shape110977o0] (by decide +kernel))
private def curve110993a0 : Chart := ⟨110993,34094801,14314916,259308902533079317705993371497839651667774462328189,105486805923102580917808410889809850753930235954095,1063039273732281674183626602949257301222072705723506956,43119793407854005815933980826869670861088851029291,17541122708189030233634296602324032936650047618014,91000095414658719346255,16086086574121440665599793840025400548159635008200754380432159894766876474106,88757729124548149276,15689703492221949862579860804334780202602578328495029242881095989192110201,218000,23,6⟩
private def box110993a0 := curve110993a0.asBox
private theorem pass110993a0 : window curve110993a0 box110993a0 qs29 0 7=true := by decide +kernel
private theorem no110993a0 {u v:ℤ} : ¬ Parameters curve110993a0 u v := by
  apply misses (b:=box110993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110993a0
private def curve110993a1 : Chart := ⟨110993,34094801,14314916,290643828327750923850352396308607662073041856823487162729478708238849,118233846982394507748442084387364798901596586420989714173976491836460,1191497095622743764216410860253125348228962787843612167945865610068648561,-96107432072432465231803756583690393271786432912017162700689409820038,-39096482739378680438556732988015368914640914456196465375988989252871,-123457953547923919750791865184693,48641608710629273438277977828424387181193833331806969513665914796734200950485148116447459806970436106642,74779116316313939746391054474596,-29462472129613088137725419777979511255607701983301519180245027545472624831067743880419120616780630555467,218000,16,10⟩
private def box110993a1 := curve110993a1.asBox
private theorem pass110993a1 : window curve110993a1 box110993a1 qs29 0 11=true := by decide +kernel
private theorem no110993a1 {u v:ℤ} : ¬ Parameters curve110993a1 u v := by
  apply misses (b:=box110993a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110993a1
private def shape110993o0 : Shape 110993:=doubleShape curve110993a0 curve110993a1 17 6529 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no110993a0 no110993a1
private def curve110993a2 : Chart := ⟨110993,17677231,32479036,736785439224335382193470215902134538220363769943,148749887931480777468233027785645836735114891285,1444231494285202580696330546404062522536680036053928,134573578074539245854331553429030964870598939414,27169110016886610662179649516469167724547313737,-3413496055303268153983,-900440420056700659789428360252666227378499849026201543503387201592144515,-5414882788429304780740,-1428382881824627954377999755719637424219557919527919529665974935822560053,218000,22,12⟩
private def box110993a2 := curve110993a2.asBox
private theorem pass110993a2 : window curve110993a2 box110993a2 qs29 0 13=true := by decide +kernel
private theorem no110993a2 {u v:ℤ} : ¬ Parameters curve110993a2 u v := by
  apply misses (b:=box110993a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110993a2
private def curve110993a3 : Chart := ⟨110993,17677231,32479036,1841564593226468564317983719193624149821726888261148192169010883428,371794164561254357045627553959868831579366367996587075958338533805,3609796615327025971035050777949274648874862177925813648590595683707293,727308133828409516741116122491151278508286885897454119749218028635,146836511187248179719042222945323274163439848378352159726463196192,5187232806948194259603512639365,7395200640086523592093924011895808294509159179649325775122857142453813881286470204797668537459173224,-6433209218483803546159988119456,-9171532240969859790367661532745968398768444253796985874250405471585901576245708969196894183240746573,218000,30,9⟩
private def box110993a3 := curve110993a3.asBox
private theorem pass110993a3 : window curve110993a3 box110993a3 qs29 0 10=true := by decide +kernel
private theorem no110993a3 {u v:ℤ} : ¬ Parameters curve110993a3 u v := by
  apply misses (b:=box110993a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110993a3
private def shape110993o1 : Shape 110993:=doubleShape curve110993a2 curve110993a3 17 6529 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no110993a2 no110993a3
theorem viaConic110993 : PowerfulEuclid.Cube.Primitive.SquareGoal 110993:=squareGoal (by decide +kernel) (clearNorm 110993 17 (by norm_num) (by decide) (by decide) [shape110993o0,shape110993o1] (by decide +kernel))
private def curve111121a0 : Chart := ⟨111121,33091560,16645031,296390015127,988617260,1702118902281900,-122610977888,-408972377,4687,-3300278844028276275,-3588,2526434924764978723,217811,11,8⟩
private def box111121a0 := curve111121a0.asBox
private theorem pass111121a0 : window curve111121a0 box111121a0 qs29 0 9=true := by decide +kernel
private theorem no111121a0 {u v:ℤ} : ¬ Parameters curve111121a0 u v := by
  apply misses (b:=box111121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111121a0
private def shape111121o0 : Shape 111121:=primeShape curve111121a0 (by
  constructor
  · change Nat.Prime 111121;norm_num
  · decide +kernel) no111121a0
theorem viaConic111121 : PowerfulEuclid.Cube.Primitive.SquareGoal 111121:=squareGoal (by decide +kernel) (clearNorm 111121 111121 (by norm_num) (by decide) (by decide) [shape111121o0] (by decide +kernel))
private def curve111217a0 : Chart := ⟨111217,27945972,24386273,1828269048508631,6889227044454,9633050896618450044,415418784165048,1565368250903,63743,139521898609348648625778,-2064384,-4518563216961260070041857,217670,62,1⟩
private def box111217a0 := curve111217a0.asBox
private theorem pass111217a0 : window curve111217a0 box111217a0 qs29 0 2=true := by decide +kernel
private theorem no111217a0 {u v:ℤ} : ¬ Parameters curve111217a0 u v := by
  apply misses (b:=box111217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111217a0
private def shape111217o0 : Shape 111217:=primeShape curve111217a0 (by
  constructor
  · change Nat.Prime 111217;norm_num
  · decide +kernel) no111217a0
theorem viaConic111217 : PowerfulEuclid.Cube.Primitive.SquareGoal 111217:=squareGoal (by decide +kernel) (clearNorm 111217 111217 (by norm_num) (by decide) (by decide) [shape111217o0] (by decide +kernel))
private def shape111233o0 : Shape 111233:=badShape 111233 41 10271536 35647679 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve111233a0 : Chart := ⟨111233,30056609,21745384,20543934318228988464619807867883700543013675,9220421220705083180250490631806358949553456,43497218523548886149765548088609901187940082149,1279644285517167233095982480023264485209679,574323259720858385744269092090646783609075,-11983726781709660968,-32468261046500634741702290743145075994334873264892908322921986477,-30048224875624319419,-81411536412426314034519699016101563976038100439906250920477360348,217647,18,17⟩
private def box111233a0 := curve111233a0.asBox
private theorem pass111233a0 : window curve111233a0 box111233a0 qs29 0 18=true := by decide +kernel
private theorem no111233a0 {u v:ℤ} : ¬ Parameters curve111233a0 u v := by
  apply misses (b:=box111233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111233a0
private def curve111233a1 : Chart := ⟨111233,30056609,21745384,25377390188295934676774154146692272211954663978897880867264379003,11389747620570872953121084623371109531763462217364675034327854160,53730987914971828955313454143444657243119182409933565661023148880021,-6360721885804889863723533160157500751226442010886298802174538941,-2854785950265757486850495147695401866194847953304845117086185853,690220770847597032478967699153,-9295490256016025774792256242999002367625388405380154719625988734554013934595694676750704968247131,-681685060924685304192449812472,9180536299589633911125741397413433531209346198317807713676076621228721876878849160292305277751927,217647,24,12⟩
private def box111233a1 := curve111233a1.asBox
private theorem pass111233a1 : window curve111233a1 box111233a1 qs29 0 13=true := by decide +kernel
private theorem no111233a1 {u v:ℤ} : ¬ Parameters curve111233a1 u v := by
  apply misses (b:=box111233a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111233a1
private def shape111233o1 : Shape 111233:=doubleShape curve111233a0 curve111233a1 41 2713 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no111233a0 no111233a1
theorem viaConic111233 : PowerfulEuclid.Cube.Primitive.SquareGoal 111233:=squareGoal (by decide +kernel) (clearNorm 111233 41 (by norm_num) (by decide) (by decide) [shape111233o0,shape111233o1] (by decide +kernel))
private def shape111281o0 : Shape 111281:=badShape 111281 257 3186196 36985025 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape111281o1 : Shape 111281:=badShape 111281 257 16495180 33255871 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic111281 : PowerfulEuclid.Cube.Primitive.SquareGoal 111281:=squareGoal (by decide +kernel) (clearNorm 111281 257 (by norm_num) (by decide) (by decide) [shape111281o0,shape111281o1] (by decide +kernel))
private def shape111361o0 : Shape 111361:=badShape 111361 193 4135015 36931284 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape111361o1 : Shape 111361:=badShape 111361 193 5125159 36806940 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic111361 : PowerfulEuclid.Cube.Primitive.SquareGoal 111361:=squareGoal (by decide +kernel) (clearNorm 111361 193 (by norm_num) (by decide) (by decide) [shape111361o0,shape111361o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,43,3,7,5,3,0,0,3,5,7,3,31,11,3,0,13,3,19,5,3,0,0,3,5,0,3,157,163,3,0]
private def accepted : List ℕ:=[110881,110977,110993,111121,111217,111233,111281,111361]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6929+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6929 {b : ℕ} (lo : 110865≤b) (hi : b<111377) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6929,by omega⟩
  have eq : 16*(6929+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic110881
  · exact viaConic110977
  · exact viaConic110993
  · exact viaConic111121
  · exact viaConic111217
  · exact viaConic111233
  · exact viaConic111281
  · exact viaConic111361
#print axioms conicRange6929
end PrimeQuartic191889.AllSmall
