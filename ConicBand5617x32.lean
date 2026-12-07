import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve90001a0 : Chart := ⟨90001,26999100,269999,72593719114821167,210458467392300,377189221327185031590,-11467292606747467,-33245146502797,-1625252,96837112369053686889918043,-4135049,246377918417908779020403429,255119,11,8⟩
private def box90001a0 := curve90001a0.asBox
private theorem pass90001a0 : window curve90001a0 box90001a0 qs29 0 9=true := by decide +kernel
private theorem no90001a0 {u v:ℤ} : ¬ Parameters curve90001a0 u v := by
  apply misses (b:=box90001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90001a0
private def shape90001o0 : Shape 90001:=primeShape curve90001a0 (by
  constructor
  · change Nat.Prime 90001;norm_num
  · decide +kernel) no90001a0
theorem viaConic90001 : PowerfulEuclid.Cube.Primitive.SquareGoal 90001:=squareGoal (by decide +kernel) (clearNorm 90001 90001 (by norm_num) (by decide) (by decide) [shape90001o0] (by decide +kernel))
private def curve90017a0 : Chart := ⟨90017,23802248,12761903,289915807668810913403,3267763352305611178,1405763888477275330611986,24712531968065091000,278545371352000067,-10884808,-1304303032158199518921113588961,-1346424927,-161339190811586427589241397990256,255085,73,1⟩
private def box90017a0 := curve90017a0.asBox
private theorem pass90017a0 : window curve90017a0 box90017a0 qs29 0 2=true := by decide +kernel
private theorem no90017a0 {u v:ℤ} : ¬ Parameters curve90017a0 u v := by
  apply misses (b:=box90017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90017a0
private def shape90017o0 : Shape 90017:=primeShape curve90017a0 (by
  constructor
  · change Nat.Prime 90017;norm_num
  · decide +kernel) no90017a0
theorem viaConic90017 : PowerfulEuclid.Cube.Primitive.SquareGoal 90017:=squareGoal (by decide +kernel) (clearNorm 90017 90017 (by norm_num) (by decide) (by decide) [shape90017o0] (by decide +kernel))
private def shape90049o0 : Shape 90049:=badShape 90049 17 1889657 26955900 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve90049a0 : Chart := ⟨90049,26628345,4595932,116880324443308302761395834245427822328645,14619703811852400469156213803008961728256,585125639951618160226098406077976609708653495,-27289122369819225116818357713881101741611,-3413396465421893797919179265837488480627,-966959254715589899,132100804901347304372930831737935566513810362685968276643563047,-4942600757923502995,675231696934062336478986711635975573490170677820865679811150834,255017,12,11⟩
private def box90049a0 := curve90049a0.asBox
private theorem pass90049a0 : window curve90049a0 box90049a0 qs29 0 12=true := by decide +kernel
private theorem no90049a0 {u v:ℤ} : ¬ Parameters curve90049a0 u v := by
  apply misses (b:=box90049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90049a0
private def curve90049a1 : Chart := ⟨90049,26628345,4595932,349618194835876180812953571698619411882723427328158858618117,43731179551554628785551574795463120079779713813741961521408,1750256691780569900536100073433694114452614825234424889554456311,54827704353683210590446688361477808151659915839118714334054,6857996005087877105222634200651454975766566436282008255949,5132773589432125155096292891,1408834215567209463919530984728719487410235628917674530607349699985542973318414665960377513,6265052557358667962709371091,1719620055579008605273710603218279577637011139473161728875492743181427381866202627735179902,255017,13,9⟩
private def box90049a1 := curve90049a1.asBox
private theorem pass90049a1 : window curve90049a1 box90049a1 qs29 0 10=true := by decide +kernel
private theorem no90049a1 {u v:ℤ} : ¬ Parameters curve90049a1 u v := by
  apply misses (b:=box90049a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90049a1
private def shape90049o1 : Shape 90049:=doubleShape curve90049a0 curve90049a1 17 5297 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no90049a0 no90049a1
theorem viaConic90049 : PowerfulEuclid.Cube.Primitive.SquareGoal 90049:=squareGoal (by decide +kernel) (clearNorm 90049 17 (by norm_num) (by decide) (by decide) [shape90049o0,shape90049o1] (by decide +kernel))
private def shape90113o0 : Shape 90113:=badShape 90113 97 6962384 26139521 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve90113a0 : Chart := ⟨90113,21063944,16972319,59365515558021295372854046746520209976212,19128952384132646975991053518977555938125,167271403302171667340925735778108878881666056,11986800954170706104008341520623423523031,3862426570966173505890350944557519467023,381927683576686521,12899470664253462340768156121629170568921113249289078736909626,-7215673178232086663,-243706776146160983640956694784493881582693214400709000377617359,254881,89,2⟩
private def box90113a0 := curve90113a0.asBox
private theorem pass90113a0 : window curve90113a0 box90113a0 qs29 0 3=true := by decide +kernel
private theorem no90113a0 {u v:ℤ} : ¬ Parameters curve90113a0 u v := by
  apply misses (b:=box90113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90113a0
private def curve90113a1 : Chart := ⟨90113,21063944,16972319,6930001362438966283532026213660910194157156237751380093639355006,2233007914409622213299332517086211203032904858955926968026868125,19526336828460390492785662370940472660987910748824545377154648063978,-3361697140689225131601720435582181940238534246081759582327722723,-1083217149378064025593310813194842886507718942264244111005768229,-651651990256070971897475422891,6172509504972038102594512583739832195796844505553699355282790907633698342005026273806693707272699,61307223951647811958277155104,-580707844406786958960768787893958604983103107930351280027975590803917131831222011690795252492067,254881,21,12⟩
private def box90113a1 := curve90113a1.asBox
private theorem pass90113a1 : window curve90113a1 box90113a1 qs29 0 13=true := by decide +kernel
private theorem no90113a1 {u v:ℤ} : ¬ Parameters curve90113a1 u v := by
  apply misses (b:=box90113a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90113a1
private def shape90113o1 : Shape 90113:=doubleShape curve90113a0 curve90113a1 97 929 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no90113a0 no90113a1
theorem viaConic90113 : PowerfulEuclid.Cube.Primitive.SquareGoal 90113:=squareGoal (by decide +kernel) (clearNorm 90113 97 (by norm_num) (by decide) (by decide) [shape90113o0,shape90113o1] (by decide +kernel))
private def curve90289a0 : Chart := ⟨90289,26739900,4585087,2381251937,393559650,11785126031580,-565720442,-93499027,-214,599162370541217,-847,2371451064712200,254508,16,8⟩
private def box90289a0 := curve90289a0.asBox
private theorem pass90289a0 : window curve90289a0 box90289a0 qs29 0 9=true := by decide +kernel
private theorem no90289a0 {u v:ℤ} : ¬ Parameters curve90289a0 u v := by
  apply misses (b:=box90289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90289a0
private def shape90289o0 : Shape 90289:=primeShape curve90289a0 (by
  constructor
  · change Nat.Prime 90289;norm_num
  · decide +kernel) no90289a0
theorem viaConic90289 : PowerfulEuclid.Cube.Primitive.SquareGoal 90289:=squareGoal (by decide +kernel) (clearNorm 90289 90289 (by norm_num) (by decide) (by decide) [shape90289o0] (by decide +kernel))
private def curve90353a0 : Chart := ⟨90353,20384624,17946551,144911255047885,61083855248,654021764411348788,-66844875829787,-28176850155,44107,-13306557765729496007146,228201,-68845529931694214485835,254373,40,3⟩
private def box90353a0 := curve90353a0.asBox
private theorem pass90353a0 : window curve90353a0 box90353a0 qs29 0 4=true := by decide +kernel
private theorem no90353a0 {u v:ℤ} : ¬ Parameters curve90353a0 u v := by
  apply misses (b:=box90353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90353a0
private def shape90353o0 : Shape 90353:=primeShape curve90353a0 (by
  constructor
  · change Nat.Prime 90353;norm_num
  · decide +kernel) no90353a0
theorem viaConic90353 : PowerfulEuclid.Cube.Primitive.SquareGoal 90353:=squareGoal (by decide +kernel) (clearNorm 90353 90353 (by norm_num) (by decide) (by decide) [shape90353o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,5,13,3,23,11,3,0,0,3,0,5,3,7,0,3,5,29,3,19,7,3,31,43,3,0,5,3,13,0,3]
private def accepted : List ℕ:=[90001,90017,90049,90113,90289,90353]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5617+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5617 {b : ℕ} (lo : 89873≤b) (hi : b<90385) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5617,by omega⟩
  have eq : 16*(5617+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic90001
  · exact viaConic90017
  · exact viaConic90049
  · exact viaConic90113
  · exact viaConic90289
  · exact viaConic90353
#print axioms conicRange5617
end PrimeQuartic191889.AllSmall
