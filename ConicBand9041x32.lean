import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape144689o0 : Shape 144689:=badShape 144689 41 7359487 54542540 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve144689a0 : Chart := ⟨144689,38420863,39406700,376914410204454831883971511389719699503315819687570244,73612024052378630285519964257351714485430876083363281,1750238690420265940637251931160807002952349415426648522425,-75845046121413014898290694707842246645322397802661541,-14812666239835988787396021555798848132682266913354205,606652261421382717897843,-213659190648973033136661634527829402229953076321109035554753010295621481755459865,-6135951440716730875739645,2161044311634585716124898670758864659236572143216225891893995278347966916951933682,178690,11,9⟩
private def box144689a0 := curve144689a0.asBox
private theorem pass144689a0 : window curve144689a0 box144689a0 qs29 0 10=true := by decide +kernel
private theorem no144689a0 {u v:ℤ} : ¬ Parameters curve144689a0 u v := by
  apply misses (b:=box144689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144689a0
private def curve144689a1 : Chart := ⟨144689,38420863,39406700,502231524734069900592252807959431827727953211983744917682450639297486455243,98086669221582114133040417742931537697472812884464918950447768646869691969,2332160889422249986535577403051249613380462418146051855469925468169637150963512,-228667014828578779406303527310586255569216957955385445029650055815245845962,-44659056114117102239134073385411316262435229883401125313299428728505642939,-6520411749799729698927203119362538,6923617737854427725315524808204432174263922816821038785950939463044126715924678063198261711999000912972786271445,436848727132201541059958468596774271,-463862362070085106616177458712410697199080463983508709644314962158941244949835383627139007718983268183379254079713,178690,22,4⟩
private def box144689a1 := curve144689a1.asBox
private theorem pass144689a1 : window curve144689a1 box144689a1 qs29 0 5=true := by decide +kernel
private theorem no144689a1 {u v:ℤ} : ¬ Parameters curve144689a1 u v := by
  apply misses (b:=box144689a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144689a1
private def shape144689o1 : Shape 144689:=doubleShape curve144689a0 curve144689a1 41 3529 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no144689a0 no144689a1
theorem viaConic144689 : PowerfulEuclid.Cube.Primitive.SquareGoal 144689:=squareGoal (by decide +kernel) (clearNorm 144689 41 (by norm_num) (by decide) (by decide) [shape144689o0,shape144689o1] (by decide +kernel))
private def curve144721a0 : Chart := ⟨144721,48126375,26737856,41075920361045940493581596001934784843954511487,18338118861732114900995288709417525476049293025,157274328966711712043884565746167153407152337479320,-12459907703852897058885328212908996177369986031,-5562657305572005678419761870065814864563068402,809154167914126675993,-38602607275640574661667375923571406427431319119993323188027139365085673,905171734417743026497,-43183351660677428371257801995457012063812582764615498772032893798278074,178660,24,5⟩
private def box144721a0 := curve144721a0.asBox
private theorem pass144721a0 : window curve144721a0 box144721a0 qs29 0 6=true := by decide +kernel
private theorem no144721a0 {u v:ℤ} : ¬ Parameters curve144721a0 u v := by
  apply misses (b:=box144721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144721a0
private def curve144721a1 : Chart := ⟨144721,48126375,26737856,126577715764840796491300109446624432172253366255177339370957348852,56509925430423796069113454420211119920526034632871019173883396525,484649525525551388932643045264813040341076969238499804678721570547545,31885287697811093506019922969008319199605166873836845829933779147,14235011425537241299309013414300383791279247857058637771780840188,-559077229624534833833236261039,-68254718869774599080805342450159088528279631311600525011850949496522859120894839447086764255103925,3086168953917593034471630861279,376773696320519207860026542568601915358929620810706466594068815085283707000245502145257650178248566,178660,12,11⟩
private def box144721a1 := curve144721a1.asBox
private theorem pass144721a1 : window curve144721a1 box144721a1 qs29 0 12=true := by decide +kernel
private theorem no144721a1 {u v:ℤ} : ¬ Parameters curve144721a1 u v := by
  apply misses (b:=box144721a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144721a1
private def shape144721o0 : Shape 144721:=doubleShape curve144721a0 curve144721a1 17 8513 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no144721a0 no144721a1
private def curve144721a2 : Chart := ⟨144721,45187560,31450681,23293711939494921814889461169489038013248933,9971532405898061317113373192868458489156476,73588171876649167124751077668710056374323712572,752067457454991020069329797544050208275560,321943752155647686053247985347850846235917,19876334356418340997,47223960194893603223739186622008234568880187818784763718010112935,26771092553355545727,63605138978014594327209015137235629802847582386928275537820917752,178660,13,12⟩
private def box144721a2 := curve144721a2.asBox
private theorem pass144721a2 : window curve144721a2 box144721a2 qs29 0 13=true := by decide +kernel
private theorem no144721a2 {u v:ℤ} : ¬ Parameters curve144721a2 u v := by
  apply misses (b:=box144721a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144721a2
private def curve144721a3 : Chart := ⟨144721,45187560,31450681,2981497138719612093991570654822211119962363785284540321962532,1276314200565220659139531892224048925220522637932443169861051,9418976440397469392259998686984257073496583362405222003652374064,105088163992242864702418156638784296308937255789185207861049,44985961674350538084309865368541909783836970028584645110625,10461605863737286993609437249,3473133462761271008198782337343638862434078555777361342355168515945339495988245231993323956,8804650374191790081265936706,2923043196314299025291247935079849586273404440437180875779640065043740443739977929571830313,178660,14,11⟩
private def box144721a3 := curve144721a3.asBox
private theorem pass144721a3 : window curve144721a3 box144721a3 qs29 0 12=true := by decide +kernel
private theorem no144721a3 {u v:ℤ} : ¬ Parameters curve144721a3 u v := by
  apply misses (b:=box144721a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144721a3
private def shape144721o1 : Shape 144721:=doubleShape curve144721a2 curve144721a3 17 8513 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no144721a2 no144721a3
theorem viaConic144721 : PowerfulEuclid.Cube.Primitive.SquareGoal 144721:=squareGoal (by decide +kernel) (clearNorm 144721 17 (by norm_num) (by decide) (by decide) [shape144721o0,shape144721o1] (by decide +kernel))
private def curve144737a0 : Chart := ⟨144737,49168753,24789112,119953453075910389,19654638942736,841049324374426257773,-3351153846743282,-549093979459,1072152,-25191813823432542613351337,-4970599,116791653234746540491816032,178646,10,6⟩
private def box144737a0 := curve144737a0.asBox
private theorem pass144737a0 : window curve144737a0 box144737a0 qs29 0 7=true := by decide +kernel
private theorem no144737a0 {u v:ℤ} : ¬ Parameters curve144737a0 u v := by
  apply misses (b:=box144737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144737a0
private def shape144737o0 : Shape 144737:=primeShape curve144737a0 (by
  constructor
  · change Nat.Prime 144737;norm_num
  · decide +kernel) no144737a0
theorem viaConic144737 : PowerfulEuclid.Cube.Primitive.SquareGoal 144737:=squareGoal (by decide +kernel) (clearNorm 144737 144737 (by norm_num) (by decide) (by decide) [shape144737o0] (by decide +kernel))
private def curve144817a0 : Chart := ⟨144817,42753537,34774012,1166971963974371724033513,7071301335637556380813,7592544061449445701197405412,-264065639713897676295013,-1600113600369133240736,-7277577472,12503328173395860282658061113203411005,-6711346923,11530509072096280855497719215931373478,178572,12,6⟩
private def box144817a0 := curve144817a0.asBox
private theorem pass144817a0 : window curve144817a0 box144817a0 qs29 0 7=true := by decide +kernel
private theorem no144817a0 {u v:ℤ} : ¬ Parameters curve144817a0 u v := by
  apply misses (b:=box144817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144817a0
private def shape144817o0 : Shape 144817:=primeShape curve144817a0 (by
  constructor
  · change Nat.Prime 144817;norm_num
  · decide +kernel) no144817a0
theorem viaConic144817 : PowerfulEuclid.Cube.Primitive.SquareGoal 144817:=squareGoal (by decide +kernel) (clearNorm 144817 144817 (by norm_num) (by decide) (by decide) [shape144817o0] (by decide +kernel))
private def curve144961a0 : Chart := ⟨144961,48867705,25653716,1418609633701121,14697597558915,9862233501438200520,-445191658526574,-4612437190729,98684,-305426094658787721165743,-896501,2774662552062115954083841,178439,21,3⟩
private def box144961a0 := curve144961a0.asBox
private theorem pass144961a0 : window curve144961a0 box144961a0 qs29 0 4=true := by decide +kernel
private theorem no144961a0 {u v:ℤ} : ¬ Parameters curve144961a0 u v := by
  apply misses (b:=box144961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144961a0
private def shape144961o0 : Shape 144961:=primeShape curve144961a0 (by
  constructor
  · change Nat.Prime 144961;norm_num
  · decide +kernel) no144961a0
theorem viaConic144961 : PowerfulEuclid.Cube.Primitive.SquareGoal 144961:=squareGoal (by decide +kernel) (clearNorm 144961 144961 (by norm_num) (by decide) (by decide) [shape144961o0] (by decide +kernel))
private def curve145009a0 : Chart := ⟨145009,51776748,19192735,2211441420194391797928,343118536678881709943,14764508944842725287475550,-373343819099846361527,-57926555828181948570,264737628,-659884924476759515619287178160423,-268651661,669641041845177368472444514191993,178394,15,4⟩
private def box145009a0 := curve145009a0.asBox
private theorem pass145009a0 : window curve145009a0 box145009a0 qs29 0 5=true := by decide +kernel
private theorem no145009a0 {u v:ℤ} : ¬ Parameters curve145009a0 u v := by
  apply misses (b:=box145009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145009a0
private def shape145009o0 : Shape 145009:=primeShape curve145009a0 (by
  constructor
  · change Nat.Prime 145009;norm_num
  · decide +kernel) no145009a0
theorem viaConic145009 : PowerfulEuclid.Cube.Primitive.SquareGoal 145009:=squareGoal (by decide +kernel) (clearNorm 145009 145009 (by norm_num) (by decide) (by decide) [shape145009o0] (by decide +kernel))
private def curve145121a0 : Chart := ⟨145121,53187860,15076969,5684062093032250732,311125800619711015,40742468460057310061230,1354360983120055833,74133012325440028,14157275,137436670846664969663674337249,-31916226,-309837864096711444686140103801,178291,9,6⟩
private def box145121a0 := curve145121a0.asBox
private theorem pass145121a0 : window curve145121a0 box145121a0 qs29 0 7=true := by decide +kernel
private theorem no145121a0 {u v:ℤ} : ¬ Parameters curve145121a0 u v := by
  apply misses (b:=box145121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145121a0
private def shape145121o0 : Shape 145121:=primeShape curve145121a0 (by
  constructor
  · change Nat.Prime 145121;norm_num
  · decide +kernel) no145121a0
theorem viaConic145121 : PowerfulEuclid.Cube.Primitive.SquareGoal 145121:=squareGoal (by decide +kernel) (clearNorm 145121 145121 (by norm_num) (by decide) (by decide) [shape145121o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,199,0,3,0,0,3,71,5,3,0,13,3,5,11,3,19,37,3,0,7,3,0,5,3,11,239,3,5,0,3,23]
private def accepted : List ℕ:=[144689,144721,144737,144817,144961,145009,145121]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9041+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9041 {b : ℕ} (lo : 144657≤b) (hi : b<145169) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9041,by omega⟩
  have eq : 16*(9041+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic144689
  · exact viaConic144721
  · exact viaConic144737
  · exact viaConic144817
  · exact viaConic144961
  · exact viaConic145009
  · exact viaConic145121
#print axioms conicRange9041
end PrimeQuartic191889.AllSmall
