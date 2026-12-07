import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve102673a0 : Chart := ⟨102673,25383384,20929319,2888935846009,74236500,14554706611474848,161552558281,4151389,13457,10952862861060582861,2160,1758057797420737087,231119,17,7⟩
private def box102673a0 := curve102673a0.asBox
private theorem pass102673a0 : window curve102673a0 box102673a0 qs29 0 8=true := by decide +kernel
private theorem no102673a0 {u v:ℤ} : ¬ Parameters curve102673a0 u v := by
  apply misses (b:=box102673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102673a0
private def shape102673o0 : Shape 102673:=primeShape curve102673a0 (by
  constructor
  · change Nat.Prime 102673;norm_num
  · decide +kernel) no102673a0
theorem viaConic102673 : PowerfulEuclid.Cube.Primitive.SquareGoal 102673:=squareGoal (by decide +kernel) (clearNorm 102673 102673 (by norm_num) (by decide) (by decide) [shape102673o0] (by decide +kernel))
private def curve102769a0 : Chart := ⟨102769,29067103,15507900,815909809789391983524881,279659103366200931,4398888461340987411272622280,204229186415192154725103,70001059515173774,3968238869,4369345721657768365603461662398777863,-17744694614,-19538316127966072162472769988011293749,230957,20,5⟩
private def box102769a0 := curve102769a0.asBox
private theorem pass102769a0 : window curve102769a0 box102769a0 qs29 0 6=true := by decide +kernel
private theorem no102769a0 {u v:ℤ} : ¬ Parameters curve102769a0 u v := by
  apply misses (b:=box102769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102769a0
private def shape102769o0 : Shape 102769:=primeShape curve102769a0 (by
  constructor
  · change Nat.Prime 102769;norm_num
  · decide +kernel) no102769a0
theorem viaConic102769 : PowerfulEuclid.Cube.Primitive.SquareGoal 102769:=squareGoal (by decide +kernel) (clearNorm 102769 102769 (by norm_num) (by decide) (by decide) [shape102769o0] (by decide +kernel))
private def curve102881a0 : Chart := ⟨102881,28686796,16309865,86855415210301,28317567964500,336417036906881414,-17643576313404,-5752354878299,-24158,1650930069596547160761,192731,-13171015946825570446255,230768,46,3⟩
private def box102881a0 := curve102881a0.asBox
private theorem pass102881a0 : window curve102881a0 box102881a0 qs29 0 4=true := by decide +kernel
private theorem no102881a0 {u v:ℤ} : ¬ Parameters curve102881a0 u v := by
  apply misses (b:=box102881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102881a0
private def shape102881o0 : Shape 102881:=primeShape curve102881a0 (by
  constructor
  · change Nat.Prime 102881;norm_num
  · decide +kernel) no102881a0
theorem viaConic102881 : PowerfulEuclid.Cube.Primitive.SquareGoal 102881:=squareGoal (by decide +kernel) (clearNorm 102881 102881 (by norm_num) (by decide) (by decide) [shape102881o0] (by decide +kernel))
private def curve102913a0 : Chart := ⟨102913,11447551,30966336,23065659589776044,309083877,78040879666111362461,11267153751337263,150981833,-328192,-12511186240083585002053837,-2703355,-103056070465036198119476558,230714,25,6⟩
private def box102913a0 := curve102913a0.asBox
private theorem pass102913a0 : window curve102913a0 box102913a0 qs29 0 7=true := by decide +kernel
private theorem no102913a0 {u v:ℤ} : ¬ Parameters curve102913a0 u v := by
  apply misses (b:=box102913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102913a0
private def shape102913o0 : Shape 102913:=primeShape curve102913a0 (by
  constructor
  · change Nat.Prime 102913;norm_num
  · decide +kernel) no102913a0
theorem viaConic102913 : PowerfulEuclid.Cube.Primitive.SquareGoal 102913:=squareGoal (by decide +kernel) (clearNorm 102913 102913 (by norm_num) (by decide) (by decide) [shape102913o0] (by decide +kernel))
private def curve102929a0 : Chart := ⟨102929,32260160,7053433,435999013690777402653,187178114159486148608,1962393989053124496574696,148623190255618757668,63805209642385222965,-194259551,-129948017450289369747616474153922,-171375428,-114639908275577191385292686267865,230688,14,11⟩
private def box102929a0 := curve102929a0.asBox
private theorem pass102929a0 : window curve102929a0 box102929a0 qs29 0 12=true := by decide +kernel
private theorem no102929a0 {u v:ℤ} : ¬ Parameters curve102929a0 u v := by
  apply misses (b:=box102929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102929a0
private def shape102929o0 : Shape 102929:=primeShape curve102929a0 (by
  constructor
  · change Nat.Prime 102929;norm_num
  · decide +kernel) no102929a0
theorem viaConic102929 : PowerfulEuclid.Cube.Primitive.SquareGoal 102929:=squareGoal (by decide +kernel) (clearNorm 102929 102929 (by norm_num) (by decide) (by decide) [shape102929o0] (by decide +kernel))
private def curve103057a0 : Chart := ⟨103057,33060753,1236428,5098657013300060073449400426046840157279617,4556112511425727137837558842182643274219723,10757896726580340201075151867220971779355240272,-1636370695086473317060481004477306182364193,-1462245641894706751179412362858831811196714,8163704497930333297,-28186460459325606820851710358755228599891955194018636067587712034,2283922123457410028,-7885596623607802255904072682670600038705087506965168945199718983,230473,44,9⟩
private def box103057a0 := curve103057a0.asBox
private theorem pass103057a0 : window curve103057a0 box103057a0 qs29 0 10=true := by decide +kernel
private theorem no103057a0 {u v:ℤ} : ¬ Parameters curve103057a0 u v := by
  apply misses (b:=box103057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103057a0
private def curve103057a1 : Chart := ⟨103057,33060753,1236428,2564305479655628798774502948779788203609121578464363490785386694273993,2291439539569003609193492650360008954703685157525651165384097409587653,5410548984483304488489846186834762568593151206553855214000315881019943264,784581037160254044651563967597194315858649866614681210897152176179767,701094321565190638963187444765648920734420562930652374711125066474164,-108337654035098212465357906129366,-179344807495069012610010882518347611026507798056983856759680003455930607667289631630696367880095797116643,-345266996773276600195105260619223,-571563447835440948992825323057684769730604556601445912017757082662177609728791166615061914953887070915318,230473,22,20⟩
private def box103057a1 := curve103057a1.asBox
private theorem pass103057a1 : window curve103057a1 box103057a1 qs29 0 21=true := by decide +kernel
private theorem no103057a1 {u v:ℤ} : ¬ Parameters curve103057a1 u v := by
  apply misses (b:=box103057a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103057a1
private def shape103057o0 : Shape 103057:=doubleShape curve103057a0 curve103057a1 257 401 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no103057a0 no103057a1
private def curve103057a2 : Chart := ⟨103057,31221487,10943532,443813409821613342907216651924633717803844137083,40009078992941439654484458195601649217182638897,2389788870413599467036530009337081666889511217689136,122243395937029541693480725227125421822326679351,11020049363483319124663754412904723539484082456,-5977496826543647468810,-3934629776651015147586728524805963486327907862904744788307654227185536043,-1094780116731020696463,-720628478972542478418777495048028682398792173165925260615985331487063911,230473,15,7⟩
private def box103057a2 := curve103057a2.asBox
private theorem pass103057a2 : window curve103057a2 box103057a2 qs29 0 8=true := by decide +kernel
private theorem no103057a2 {u v:ℤ} : ¬ Parameters curve103057a2 u v := by
  apply misses (b:=box103057a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103057a2
private def curve103057a3 : Chart := ⟨103057,31221487,10943532,40089454329777486291560161107640433461488256383095994059850615843791144464,3614001085971411356381600356415230417876949981869514005075090224050472933,215868492609911408583026210356596520360701624133218039501139770455947844499629,9194611363706138649792145160482423669683186344360389625999882610506327363,828879714355131799989766003891005759464138673089344324308589090033354495,-22700919342860800613668867658876717,-1123921390578745456088050117954410082812755868509596650748657989291598694729056201873538416312216136753260094221,-65103023938378596008704039744807365,-3223247485733005422373684587825943821066587534412540283634198197389972780769532012240394907705412635481374228298,230473,11,11⟩
private def box103057a3 := curve103057a3.asBox
private theorem pass103057a3 : window curve103057a3 box103057a3 qs29 0 12=true := by decide +kernel
private theorem no103057a3 {u v:ℤ} : ¬ Parameters curve103057a3 u v := by
  apply misses (b:=box103057a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103057a3
private def shape103057o1 : Shape 103057:=doubleShape curve103057a2 curve103057a3 257 401 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no103057a2 no103057a3
theorem viaConic103057 : PowerfulEuclid.Cube.Primitive.SquareGoal 103057:=squareGoal (by decide +kernel) (clearNorm 103057 257 (by norm_num) (by decide) (by decide) [shape103057o0,shape103057o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,29,3,139,71,3,0,5,3,11,23,3,5,0,3,0,0,3,19,7,3,239,5,3,0,59,3,5,101,3,29,11]
private def accepted : List ℕ:=[102673,102769,102881,102913,102929,103057]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6417+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6417 {b : ℕ} (lo : 102673≤b) (hi : b<103185) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6417,by omega⟩
  have eq : 16*(6417+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic102673
  · exact viaConic102769
  · exact viaConic102881
  · exact viaConic102913
  · exact viaConic102929
  · exact viaConic103057
#print axioms conicRange6417
end PrimeQuartic191889.AllSmall
