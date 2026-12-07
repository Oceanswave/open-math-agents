import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve22817a0 : Chart := ⟨22817,273548,3435703,1359,4,683998,-340,-1,0,1,1,-171130,714059,124,24⟩
private def box22817a0 := curve22817a0.asBox
private theorem pass22817a0 : window curve22817a0 box22817a0 qs29 0 25=true := by decide +kernel
private theorem no22817a0 {u v:ℤ} : ¬ Parameters curve22817a0 u v := by
  apply misses (b:=box22817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22817a0
private def shape22817o0 : Shape 22817:=primeShape curve22817a0 (by
  constructor
  · change Nat.Prime 22817;norm_num
  · decide +kernel) no22817a0
theorem viaConic22817 : PowerfulEuclid.Cube.Primitive.SquareGoal 22817:=squareGoal (by decide +kernel) (clearNorm 22817 22817 (by norm_num) (by decide) (by decide) [shape22817o0] (by decide +kernel))
private def shape22849o0 : Shape 22849:=badShape 22849 73 587655 3403468 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve22849a0 : Chart := ⟨22849,1379420,3166407,73958231570736051166068618218476209,12843986440633824022692601798728386,36082705858845243168176946277076731508,-28627626161054900832026092316819567,-4971628369567624407395596637053229,464867974098247,-6492733014835061422534481182952903869562262683612367,-9173827381455097,128129308170803499691848194315035316216686032389968634,713309,197,18⟩
private def box22849a0 := curve22849a0.asBox
private theorem pass22849a0 : window curve22849a0 box22849a0 qs29 0 19=true := by decide +kernel
private theorem no22849a0 {u v:ℤ} : ¬ Parameters curve22849a0 u v := by
  apply misses (b:=box22849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22849a0
private def curve22849a1 : Chart := ⟨22849,1379420,3166407,241920190522444809307087020599236006504033297784885,42013168524804601156255033401783766988182020800548,118027904272481437405687557697734489715965890679670710,109872280817612899332326621989237326207587327403493,19081014446236379268227991653779649327991488406529,-165715674224573501845312,-8883095028879501604500401678923426100380196632260258330938011674762790901163,-51979995040459934108605,-2786358247074133492118318837080994660608153035378864730527072518930066987893,713309,70,53⟩
private def box22849a1 := curve22849a1.asBox
private theorem pass22849a1 : window curve22849a1 box22849a1 qs29 0 54=true := by decide +kernel
private theorem no22849a1 {u v:ℤ} : ¬ Parameters curve22849a1 u v := by
  apply misses (b:=box22849a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤53 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22849a1
private def shape22849o1 : Shape 22849:=doubleShape curve22849a0 curve22849a1 73 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no22849a0 no22849a1
theorem viaConic22849 : PowerfulEuclid.Cube.Primitive.SquareGoal 22849:=squareGoal (by decide +kernel) (clearNorm 22849 73 (by norm_num) (by decide) (by decide) [shape22849o0,shape22849o1] (by decide +kernel))
private def curve22961a0 : Chart := ⟨22961,2690116,2206465,8840764675,1607237632,11857643508854,2968776557,539719083,-1439,-5729897653590941,734,2922685808016505,710698,42,36⟩
private def box22961a0 := curve22961a0.asBox
private theorem pass22961a0 : window curve22961a0 box22961a0 qs29 0 37=true := by decide +kernel
private theorem no22961a0 {u v:ℤ} : ¬ Parameters curve22961a0 u v := by
  apply misses (b:=box22961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22961a0
private def shape22961o0 : Shape 22961:=primeShape curve22961a0 (by
  constructor
  · change Nat.Prime 22961;norm_num
  · decide +kernel) no22961a0
theorem viaConic22961 : PowerfulEuclid.Cube.Primitive.SquareGoal 22961:=squareGoal (by decide +kernel) (clearNorm 22961 22961 (by norm_num) (by decide) (by decide) [shape22961o0] (by decide +kernel))
private def curve22993a0 : Chart := ⟨22993,2132559,2758276,1627511,117,2376479508,278207,20,-7,-2843650606,-27,-10968366623,709956,38,36⟩
private def box22993a0 := curve22993a0.asBox
private theorem pass22993a0 : window curve22993a0 box22993a0 qs29 0 37=true := by decide +kernel
private theorem no22993a0 {u v:ℤ} : ¬ Parameters curve22993a0 u v := by
  apply misses (b:=box22993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22993a0
private def shape22993o0 : Shape 22993:=primeShape curve22993a0 (by
  constructor
  · change Nat.Prime 22993;norm_num
  · decide +kernel) no22993a0
theorem viaConic22993 : PowerfulEuclid.Cube.Primitive.SquareGoal 22993:=squareGoal (by decide +kernel) (clearNorm 22993 22993 (by norm_num) (by decide) (by decide) [shape22993o0] (by decide +kernel))
private def curve23041a0 : Chart := ⟨23041,3481840,330111,19508962,4563365,34552898010,1380387,322888,-7,-17113908909,120,293381295583,708846,38,26⟩
private def box23041a0 := curve23041a0.asBox
private theorem pass23041a0 : window curve23041a0 box23041a0 qs29 0 27=true := by decide +kernel
private theorem no23041a0 {u v:ℤ} : ¬ Parameters curve23041a0 u v := by
  apply misses (b:=box23041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23041a0
private def shape23041o0 : Shape 23041:=primeShape curve23041a0 (by
  constructor
  · change Nat.Prime 23041;norm_num
  · decide +kernel) no23041a0
theorem viaConic23041 : PowerfulEuclid.Cube.Primitive.SquareGoal 23041:=squareGoal (by decide +kernel) (clearNorm 23041 23041 (by norm_num) (by decide) (by decide) [shape23041o0] (by decide +kernel))
private def curve23057a0 : Chart := ⟨23057,3326983,1090352,12847064378544710268019936,12700451082006479638649,23425465316963540096206036877,-4054514220161955719519913,-4008243284003821876601,44117142543,-326159873023027599701585600530500051731,42821527994,-316581340678673015100040402435456283491,708477,55,17⟩
private def box23057a0 := curve23057a0.asBox
private theorem pass23057a0 : window curve23057a0 box23057a0 qs29 0 18=true := by decide +kernel
private theorem no23057a0 {u v:ℤ} : ¬ Parameters curve23057a0 u v := by
  apply misses (b:=box23057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23057a0
private def shape23057o0 : Shape 23057:=primeShape curve23057a0 (by
  constructor
  · change Nat.Prime 23057;norm_num
  · decide +kernel) no23057a0
theorem viaConic23057 : PowerfulEuclid.Cube.Primitive.SquareGoal 23057:=squareGoal (by decide +kernel) (clearNorm 23057 23057 (by norm_num) (by decide) (by decide) [shape23057o0] (by decide +kernel))
private def curve23137a0 : Chart := ⟨23137,1948752,2930543,403327990714315730375830216274523127,31757860824834728471385146893969608,489868483203016236289145300003366335848,-55811628706195490806691307851424673,-4394582021742622108951918494052529,-3144757541129993,213173394013737671101895734225978797430222778607130388,11862665136301201,-804133404906344511656784222678934462037309241557524859,706639,48,34⟩
private def box23137a0 := curve23137a0.asBox
private theorem pass23137a0 : window curve23137a0 box23137a0 qs29 0 35=true := by decide +kernel
private theorem no23137a0 {u v:ℤ} : ¬ Parameters curve23137a0 u v := by
  apply misses (b:=box23137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23137a0
private def curve23137a1 : Chart := ⟨23137,1948752,2930543,2403834827688826246971575435844316492045823671384,189276850480791544302110657272233812631225958527,2919616164267474884729569449955566623131018645207584,596670693366902950364367843880907192759722441841,46981576401927787634391425012174967663909758662,-4442169539012930486218,-3219222342516981438597612929287861530070234334633188829774899787069484967,93651544497253179035409,67868896450037794010503408765547172452075376298683043741164405977339813039,706639,194,8⟩
private def box23137a1 := curve23137a1.asBox
private theorem pass23137a1 : window curve23137a1 box23137a1 qs29 0 9=true := by decide +kernel
private theorem no23137a1 {u v:ℤ} : ¬ Parameters curve23137a1 u v := by
  apply misses (b:=box23137a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23137a1
private def shape23137o0 : Shape 23137:=doubleShape curve23137a0 curve23137a1 17 1361 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no23137a0 no23137a1
private def curve23137a2 : Chart := ⟨23137,2234097,2719288,21862348716635407531107278942560853953,4069834009124043679036140490246309824,23386023594451198349373027391045466135577,1723361364473088619167430294471143718,320816156674240814879916521840506561,-50525109391339831,-93141489997972910578170184515236909280500163835415586840,43692513733633446,80545809399178737127298808579842766119517905779066763369,706639,53,35⟩
private def box23137a2 := curve23137a2.asBox
private theorem pass23137a2 : window curve23137a2 box23137a2 qs29 0 36=true := by decide +kernel
private theorem no23137a2 {u v:ℤ} : ¬ Parameters curve23137a2 u v := by
  apply misses (b:=box23137a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23137a2
private def curve23137a3 : Chart := ⟨23137,2234097,2719288,4607314641652988168508356583188064578062770143016164369,857684874487098306811630692996304902779898681083486016,4928416901858976272115418615413573144099425758225213067241,-1860948614934188082552405494223735509410829048150796661,-346429016329157298025139554409009918058316231162212175,-18315432644813082636864062,36459535359229685461503173245820668596649516429196164836508167347833624568174596365,31044274632818692135988045,-61798148622900925925767942335953541627180157038811525697527405488498115296889824652,706639,82,22⟩
private def box23137a3 := curve23137a3.asBox
private theorem pass23137a3 : window curve23137a3 box23137a3 qs29 0 23=true := by decide +kernel
private theorem no23137a3 {u v:ℤ} : ¬ Parameters curve23137a3 u v := by
  apply misses (b:=box23137a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23137a3
private def shape23137o1 : Shape 23137:=doubleShape curve23137a2 curve23137a3 17 1361 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no23137a2 no23137a3
theorem viaConic23137 : PowerfulEuclid.Cube.Primitive.SquareGoal 23137:=squareGoal (by decide +kernel) (clearNorm 23137 17 (by norm_num) (by decide) (by decide) [shape23137o0,shape23137o1] (by decide +kernel))
private def curve23201a0 : Chart := ⟨23201,3261751,1360060,277185195916963152339937,216919369746500122125,500441754392905512580079812,-114531768500906261674720,-89630180129140984127,-1824416254,377253611470314290331108525324668249,-14479564589,2994090861524371741855235679350111790,705177,42,24⟩
private def box23201a0 := curve23201a0.asBox
private theorem pass23201a0 : window curve23201a0 box23201a0 qs29 0 25=true := by decide +kernel
private theorem no23201a0 {u v:ℤ} : ¬ Parameters curve23201a0 u v := by
  apply misses (b:=box23201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23201a0
private def shape23201o0 : Shape 23201:=primeShape curve23201a0 (by
  constructor
  · change Nat.Prime 23201;norm_num
  · decide +kernel) no23201a0
theorem viaConic23201 : PowerfulEuclid.Cube.Primitive.SquareGoal 23201:=squareGoal (by decide +kernel) (clearNorm 23201 23201 (by norm_num) (by decide) (by decide) [shape23201o0] (by decide +kernel))
private def curve23297a0 : Chart := ⟨23297,3400423,1039988,82910199439,24389,152888349851552,10184876687,2996,-1123,-21091232776347675,-8702,-163433577577718137,702996,45,21⟩
private def box23297a0 := curve23297a0.asBox
private theorem pass23297a0 : window curve23297a0 box23297a0 qs29 0 22=true := by decide +kernel
private theorem no23297a0 {u v:ℤ} : ¬ Parameters curve23297a0 u v := by
  apply misses (b:=box23297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23297a0
private def shape23297o0 : Shape 23297:=primeShape curve23297a0 (by
  constructor
  · change Nat.Prime 23297;norm_num
  · decide +kernel) no23297a0
theorem viaConic23297 : PowerfulEuclid.Cube.Primitive.SquareGoal 23297:=squareGoal (by decide +kernel) (clearNorm 23297 23297 (by norm_num) (by decide) (by decide) [shape23297o0] (by decide +kernel))
private def ws : Array ℕ:=#[151,0,3,0,5,3,7,11,3,5,0,3,0,7,3,0,0,3,11,5,3,0,13,3,5,0,3,7,67,3,31,0]
private def accepted : List ℕ:=[22817,22849,22961,22993,23041,23057,23137,23201,23297]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1425+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1425 {b : ℕ} (lo : 22801≤b) (hi : b<23313) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1425,by omega⟩
  have eq : 16*(1425+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic22817
  · exact viaConic22849
  · exact viaConic22961
  · exact viaConic22993
  · exact viaConic23041
  · exact viaConic23057
  · exact viaConic23137
  · exact viaConic23201
  · exact viaConic23297
#print axioms conicRange1425
end PrimeQuartic191889.AllSmall
