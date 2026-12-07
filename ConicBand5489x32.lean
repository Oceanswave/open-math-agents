import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape87953o0 : Shape 87953:=badShape 87953 281 86609 26083964 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape87953o1 : Shape 87953:=badShape 87953 281 6281116 25316561 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic87953 : PowerfulEuclid.Cube.Primitive.SquareGoal 87953:=squareGoal (by decide +kernel) (clearNorm 87953 281 (by norm_num) (by decide) (by decide) [shape87953o0,shape87953o1] (by decide +kernel))
private def curve88001a0 : Chart := ⟨88001,21014201,15488660,20882562050056835205,1241164005242497961,91261375398743985890552,1385196658002030814,82329755705892611,-22781876,-137912664108098042821298375497,58447035,353815739584801975579531944521,259455,29,5⟩
private def box88001a0 := curve88001a0.asBox
private theorem pass88001a0 : window curve88001a0 box88001a0 qs29 0 6=true := by decide +kernel
private theorem no88001a0 {u v:ℤ} : ¬ Parameters curve88001a0 u v := by
  apply misses (b:=box88001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88001a0
private def shape88001o0 : Shape 88001:=primeShape curve88001a0 (by
  constructor
  · change Nat.Prime 88001;norm_num
  · decide +kernel) no88001a0
theorem viaConic88001 : PowerfulEuclid.Cube.Primitive.SquareGoal 88001:=squareGoal (by decide +kernel) (clearNorm 88001 88001 (by norm_num) (by decide) (by decide) [shape88001o0] (by decide +kernel))
private def curve88129a0 : Chart := ⟨88129,26139592,1093185,2323932053479,1043668476,11881318215999040,881817317597,396020587,-528,-2380420861073714005,-23437,-105662734320046657453,259172,11,9⟩
private def box88129a0 := curve88129a0.asBox
private theorem pass88129a0 : window curve88129a0 box88129a0 qs29 0 10=true := by decide +kernel
private theorem no88129a0 {u v:ℤ} : ¬ Parameters curve88129a0 u v := by
  apply misses (b:=box88129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88129a0
private def shape88129o0 : Shape 88129:=primeShape curve88129a0 (by
  constructor
  · change Nat.Prime 88129;norm_num
  · decide +kernel) no88129a0
theorem viaConic88129 : PowerfulEuclid.Cube.Primitive.SquareGoal 88129:=squareGoal (by decide +kernel) (clearNorm 88129 88129 (by norm_num) (by decide) (by decide) [shape88129o0] (by decide +kernel))
private def curve88177a0 : Chart := ⟨88177,21856032,14418953,22078422202280154191,954251342831691234,100131914562476214002706,7924590874882944852,342508690814321159,30697686,1103283125026087875885086204275,-67451197,-2424214235982161113239496258009,259066,19,8⟩
private def box88177a0 := curve88177a0.asBox
private theorem pass88177a0 : window curve88177a0 box88177a0 qs29 0 9=true := by decide +kernel
private theorem no88177a0 {u v:ℤ} : ¬ Parameters curve88177a0 u v := by
  apply misses (b:=box88177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88177a0
private def shape88177o0 : Shape 88177:=primeShape curve88177a0 (by
  constructor
  · change Nat.Prime 88177;norm_num
  · decide +kernel) no88177a0
theorem viaConic88177 : PowerfulEuclid.Cube.Primitive.SquareGoal 88177:=squareGoal (by decide +kernel) (clearNorm 88177 88177 (by norm_num) (by decide) (by decide) [shape88177o0] (by decide +kernel))
private def curve88241a0 : Chart := ⟨88241,25379336,6555575,5195701760195361863138,1895520345226222046875,21559438788753619257799222,-681099126134624191815,-248481785577976888798,8819867,-24926746486924606615882331274539,-1853776474,5239151135819053094137068106470861,258925,27,6⟩
private def box88241a0 := curve88241a0.asBox
private theorem pass88241a0 : window curve88241a0 box88241a0 qs29 0 7=true := by decide +kernel
private theorem no88241a0 {u v:ℤ} : ¬ Parameters curve88241a0 u v := by
  apply misses (b:=box88241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88241a0
private def shape88241o0 : Shape 88241:=primeShape curve88241a0 (by
  constructor
  · change Nat.Prime 88241;norm_num
  · decide +kernel) no88241a0
theorem viaConic88241 : PowerfulEuclid.Cube.Primitive.SquareGoal 88241:=squareGoal (by decide +kernel) (clearNorm 88241 88241 (by norm_num) (by decide) (by decide) [shape88241o0] (by decide +kernel))
private def curve88273a0 : Chart := ⟨88273,26141049,2116504,56764909415192096269177596578058331614665161,17214582367500642537916815820610014947108228,268979569872281796291508548884740093371619703307,-18636131231401407321648520888976593443676482,-5651611521970488283684391579286383451087695,-58865193669972437111,5198208353550925215941783366939201878764283956689820237785755710186,71274594134674265078,-6294045216329771142619309769916232747741978043283340737282214997437,258855,13,11⟩
private def box88273a0 := curve88273a0.asBox
private theorem pass88273a0 : window curve88273a0 box88273a0 qs29 0 12=true := by decide +kernel
private theorem no88273a0 {u v:ℤ} : ¬ Parameters curve88273a0 u v := by
  apply misses (b:=box88273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88273a0
private def curve88273a1 : Chart := ⟨88273,26141049,2116504,20291941433015297146963232039753854823942132537699543423821289,6153754155335095948220962566512071288094768093089789076258220,96153023668422996037565115658802531066722300245978087222501132267,9704012121524471338628223666310602107136756059064328102160020,2942848278632144344759555979181360261422826365676070569435209,58125508829241326710034482695,2672744494821496202745217602794237220769895920746329858423755147761056855933473194136706797012,-12745284231782637380392002298,-586057463436692853574691086217665248895214116659275829662063719143406937511943728003928573185,258855,13,11⟩
private def box88273a1 := curve88273a1.asBox
private theorem pass88273a1 : window curve88273a1 box88273a1 qs29 0 12=true := by decide +kernel
private theorem no88273a1 {u v:ℤ} : ¬ Parameters curve88273a1 u v := by
  apply misses (b:=box88273a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88273a1
private def shape88273o0 : Shape 88273:=doubleShape curve88273a0 curve88273a1 41 2153 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no88273a0 no88273a1
private def curve88273a2 : Chart := ⟨88273,19283616,17775719,96893031643004129050536781491146867263823,9664088274663010021376279975819246992200,382032526852645019438492137505168427776692308,8320654071546964916415952638250413005360,829900087620696628670389976172848547887,-807050281219532795,-26476822037343897541216965512025752303688559693444950151899553,6235615767171597077,204571255103432540864932652673858550767711078265915357647052124,258855,24,7⟩
private def box88273a2 := curve88273a2.asBox
private theorem pass88273a2 : window curve88273a2 box88273a2 qs29 0 8=true := by decide +kernel
private theorem no88273a2 {u v:ℤ} : ¬ Parameters curve88273a2 u v := by
  apply misses (b:=box88273a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88273a2
private def curve88273a3 : Chart := ⟨88273,19283616,17775719,27105963572861031546404812234670746084787790862098389860207,2703542456004019287780360319417537293345851206698730682760,106874143381849267659193172881554516342581528553007374086458332,-5096608351858555202181834517048450963983787007181171382684,-508334522911775392953165238784622553993968068130630821777,-1383267966928363013881350359,27796836839104949403255608437057879845006146589826490284670284399186091034211389411436903,-749461488445064190326027194,15060464934903733635604169330904364948356338696700612813169912820259107574682214521291059,258855,20,9⟩
private def box88273a3 := curve88273a3.asBox
private theorem pass88273a3 : window curve88273a3 box88273a3 qs29 0 10=true := by decide +kernel
private theorem no88273a3 {u v:ℤ} : ¬ Parameters curve88273a3 u v := by
  apply misses (b:=box88273a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88273a3
private def shape88273o1 : Shape 88273:=doubleShape curve88273a2 curve88273a3 41 2153 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no88273a2 no88273a3
theorem viaConic88273 : PowerfulEuclid.Cube.Primitive.SquareGoal 88273:=squareGoal (by decide +kernel) (clearNorm 88273 41 (by norm_num) (by decide) (by decide) [shape88273o0,shape88273o1] (by decide +kernel))
private def curve88289a0 : Chart := ⟨88289,22247188,13902185,52704445675921944751,1476187533386473806,244101643604198200243120,-21998867257461300477,-616161562418713211,33231993,-3385947036836044859828955294772,95232130,-9703027693376229730701461341663,258820,12,12⟩
private def box88289a0 := curve88289a0.asBox
private theorem pass88289a0 : window curve88289a0 box88289a0 qs29 0 13=true := by decide +kernel
private theorem no88289a0 {u v:ℤ} : ¬ Parameters curve88289a0 u v := by
  apply misses (b:=box88289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88289a0
private def shape88289o0 : Shape 88289:=primeShape curve88289a0 (by
  constructor
  · change Nat.Prime 88289;norm_num
  · decide +kernel) no88289a0
theorem viaConic88289 : PowerfulEuclid.Cube.Primitive.SquareGoal 88289:=squareGoal (by decide +kernel) (clearNorm 88289 88289 (by norm_num) (by decide) (by decide) [shape88289o0] (by decide +kernel))
private def curve88321a0 : Chart := ⟨88321,24525415,9352044,24509656373775850831757,1479959068284704687089,118325022165296651732323536,961747767317094798528,58072920645530367749,-128536378,-596796979805448883138884040729611,15061684565,69931703374855841558484077617170863,258750,171,0⟩
private def box88321a0 := curve88321a0.asBox
private theorem pass88321a0 : window curve88321a0 box88321a0 qs29 0 1=true := by decide +kernel
private theorem no88321a0 {u v:ℤ} : ¬ Parameters curve88321a0 u v := by
  apply misses (b:=box88321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88321a0
private def shape88321o0 : Shape 88321:=primeShape curve88321a0 (by
  constructor
  · change Nat.Prime 88321;norm_num
  · decide +kernel) no88321a0
theorem viaConic88321 : PowerfulEuclid.Cube.Primitive.SquareGoal 88321:=squareGoal (by decide +kernel) (clearNorm 88321 88321 (by norm_num) (by decide) (by decide) [shape88321o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,13,7,3,179,5,3,47,0,3,5,0,3,11,13,3,7,37,3,0,5,3,0,7,3,5,0,3,0,0,3,0]
private def accepted : List ℕ:=[87953,88001,88129,88177,88241,88273,88289,88321]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5489+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5489 {b : ℕ} (lo : 87825≤b) (hi : b<88337) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5489,by omega⟩
  have eq : 16*(5489+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic87953
  · exact viaConic88001
  · exact viaConic88129
  · exact viaConic88177
  · exact viaConic88241
  · exact viaConic88273
  · exact viaConic88289
  · exact viaConic88321
#print axioms conicRange5489
end PrimeQuartic191889.AllSmall
