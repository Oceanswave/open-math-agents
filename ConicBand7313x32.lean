import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve117041a0 : Chart := ⟨117041,35399639,18712640,2880,121,16734949,119,5,0,1,1,691478,209495,15,6⟩
private def box117041a0 := curve117041a0.asBox
private theorem pass117041a0 : window curve117041a0 box117041a0 qs29 0 7=true := by decide +kernel
private theorem no117041a0 {u v:ℤ} : ¬ Parameters curve117041a0 u v := by
  apply misses (b:=box117041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117041a0
private def shape117041o0 : Shape 117041:=primeShape curve117041a0 (by
  constructor
  · change Nat.Prime 117041;norm_num
  · decide +kernel) no117041a0
theorem viaConic117041 : PowerfulEuclid.Cube.Primitive.SquareGoal 117041:=squareGoal (by decide +kernel) (clearNorm 117041 117041 (by norm_num) (by decide) (by decide) [shape117041o0] (by decide +kernel))
private def shape117137o0 : Shape 117137:=badShape 117137 41 8175508 39248017 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve117137a0 : Chart := ⟨117137,17746927,35948468,4799472963873887977557092849235239641772,250345648495941097169424918829264812603,17924872029869303547768415776413814949991093,-2229954769470011958885759380843410822083,-116316828343791442574471504090285245684,26149220350085767,-217779658892987254049604093681985681029931554364960929421242,-772995645901435333,6437772363244734343806183268436995146377132000798805660515461,209366,14,10⟩
private def box117137a0 := curve117137a0.asBox
private theorem pass117137a0 : window curve117137a0 box117137a0 qs29 0 11=true := by decide +kernel
private theorem no117137a0 {u v:ℤ} : ¬ Parameters curve117137a0 u v := by
  apply misses (b:=box117137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117137a0
private def curve117137a1 : Chart := ⟨117137,17746927,35948468,60383764297455560472585790827572823638244245351463361138127,3149681797449981976134255602071694098903619722113822693331,225518771719489660387013621800233536815468625860014009552153352,-11136433591327194030282809573290158518942576269436202109398,-580888299681439861037348979195836254726948680231446996431,826301665086324507611892971,-34367447172962217150322698575897459683802524027187143002698200007578187792322926515773585,-2483402118284787391282440203,103289385360803421227168744727464426363327382252755963423633794239170496297853319927804974,209366,12,11⟩
private def box117137a1 := curve117137a1.asBox
private theorem pass117137a1 : window curve117137a1 box117137a1 qs29 0 12=true := by decide +kernel
private theorem no117137a1 {u v:ℤ} : ¬ Parameters curve117137a1 u v := by
  apply misses (b:=box117137a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117137a1
private def shape117137o1 : Shape 117137:=doubleShape curve117137a0 curve117137a1 41 2857 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no117137a0 no117137a1
theorem viaConic117137 : PowerfulEuclid.Cube.Primitive.SquareGoal 117137:=squareGoal (by decide +kernel) (clearNorm 117137 41 (by norm_num) (by decide) (by decide) [shape117137o0,shape117137o1] (by decide +kernel))
private def curve117281a0 : Chart := ⟨117281,37589380,14149879,6117771473177,738399726,37506461688573068,-2828244274556,-341362015,7240,-125536012026809473603,35467,-614970405877741933740,209173,11,7⟩
private def box117281a0 := curve117281a0.asBox
private theorem pass117281a0 : window curve117281a0 box117281a0 qs29 0 8=true := by decide +kernel
private theorem no117281a0 {u v:ℤ} : ¬ Parameters curve117281a0 u v := by
  apply misses (b:=box117281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117281a0
private def shape117281o0 : Shape 117281:=primeShape curve117281a0 (by
  constructor
  · change Nat.Prime 117281;norm_num
  · decide +kernel) no117281a0
theorem viaConic117281 : PowerfulEuclid.Cube.Primitive.SquareGoal 117281:=squareGoal (by decide +kernel) (clearNorm 117281 117281 (by norm_num) (by decide) (by decide) [shape117281o0] (by decide +kernel))
private def curve117329a0 : Chart := ⟨117329,34134833,21212620,5747099177019839655833487,163297964479351795878107,32965415058995632202502037940,-438419038536282929376254,-12457230052378187592871,9309685131,-23411770297259533594913881150409246572,-21231839510,53393314876053825810606233794944368891,209109,29,3⟩
private def box117329a0 := curve117329a0.asBox
private theorem pass117329a0 : window curve117329a0 box117329a0 qs29 0 4=true := by decide +kernel
private theorem no117329a0 {u v:ℤ} : ¬ Parameters curve117329a0 u v := by
  apply misses (b:=box117329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117329a0
private def shape117329o0 : Shape 117329:=primeShape curve117329a0 (by
  constructor
  · change Nat.Prime 117329;norm_num
  · decide +kernel) no117329a0
theorem viaConic117329 : PowerfulEuclid.Cube.Primitive.SquareGoal 117329:=squareGoal (by decide +kernel) (clearNorm 117329 117329 (by norm_num) (by decide) (by decide) [shape117329o0] (by decide +kernel))
private def curve117361a0 : Chart := ⟨117361,39739284,6105185,283173937805,117516922362,1493804229753648,-40648962698,-16869281935,-1838,394126266424383637,7379,-1582294733376238769,209067,13,8⟩
private def box117361a0 := curve117361a0.asBox
private theorem pass117361a0 : window curve117361a0 box117361a0 qs29 0 9=true := by decide +kernel
private theorem no117361a0 {u v:ℤ} : ¬ Parameters curve117361a0 u v := by
  apply misses (b:=box117361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117361a0
private def shape117361o0 : Shape 117361:=primeShape curve117361a0 (by
  constructor
  · change Nat.Prime 117361;norm_num
  · decide +kernel) no117361a0
theorem viaConic117361 : PowerfulEuclid.Cube.Primitive.SquareGoal 117361:=squareGoal (by decide +kernel) (clearNorm 117361 117361 (by norm_num) (by decide) (by decide) [shape117361o0] (by decide +kernel))
private def shape117409o0 : Shape 117409:=badShape 117409 137 4547727 39972320 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve117409a0 : Chart := ⟨117409,32385455,23867352,10795815621323204809406940910445099092960245428,368178626145571344884776591787212036037531113,59836339921193131172375895071442158756200179960087,-1303209988435827120168175793903190839308703157,-44444447733415406548842363088319025224730955,-452145029636377536421,3265891278231079516453122959006684842994882476212343673518438662515436,1336029692825938919004,-9650283504757405041822130391537440466441504914753981552412316016070845,209002,24,4⟩
private def box117409a0 := curve117409a0.asBox
private theorem pass117409a0 : window curve117409a0 box117409a0 qs29 0 5=true := by decide +kernel
private theorem no117409a0 {u v:ℤ} : ¬ Parameters curve117409a0 u v := by
  apply misses (b:=box117409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117409a0
private def curve117409a1 : Chart := ⟨117409,32385455,23867352,19105559917121231300384969564640826968035779491972198815423817214689753,651572706385793698062208955602462996006191293907993743101291027976057,105893507048008446020054952448839585227353043460133564048558453980562010804,-327543780284056599973272801793215485235277538767118568308927695551638,-11170496353172245005603731779252514894310204880434677228135320244205,429757615157804452140409867080407,-780193809303441761846318489474811615917550330792854587621987457673186118420959418771528905496952700145836,2257157597202464091962338183841066,-4097706059991415910860261597079666989919805027768930225440615339132564824209506560729662055198943430368111,209002,35,2⟩
private def box117409a1 := curve117409a1.asBox
private theorem pass117409a1 : window curve117409a1 box117409a1 qs29 0 3=true := by decide +kernel
private theorem no117409a1 {u v:ℤ} : ¬ Parameters curve117409a1 u v := by
  apply misses (b:=box117409a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117409a1
private def shape117409o1 : Shape 117409:=doubleShape curve117409a0 curve117409a1 137 857 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no117409a0 no117409a1
theorem viaConic117409 : PowerfulEuclid.Cube.Primitive.SquareGoal 117409:=squareGoal (by decide +kernel) (clearNorm 117409 137 (by norm_num) (by decide) (by decide) [shape117409o0,shape117409o1] (by decide +kernel))
private def curve117457a0 : Chart := ⟨117457,38797488,10733543,148809693035822134173613224072068037452567,68902202120983416898925655107433185003664,674421063139060322467391684713771544868441804,-44409225949348712539791935418234123061388,-20562460683672369591510153777445107120793,-926695229536373168,186513398489467042548921221607414650581976248150680039803895793,-4692888650137778735,944524783307400472603733714956884330487648873975526141876372892,208938,50,2⟩
private def box117457a0 := curve117457a0.asBox
private theorem pass117457a0 : window curve117457a0 box117457a0 qs29 0 3=true := by decide +kernel
private theorem no117457a0 {u v:ℤ} : ¬ Parameters curve117457a0 u v := by
  apply misses (b:=box117457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117457a0
private def curve117457a1 : Chart := ⟨117457,38797488,10733543,2158052792112429549027864351592824389945433337253769251900326,999226506260497651308292465021097918712989787502144811808807,9780520533809132198439952473558308166725865112341097566012190818,-726623714016069399892955705859095515318941477519547056712965,-336442962737529682554897545922422154054452510218862731619579,-9383452216041882058333679907,30900970451155515076736550513643517520934298863349455215949040647383669100440313842257304592,10330360803904937695739567977,-34019267813343635941328100565345268013907500328931992728018790209209123120991570544190082469,208938,14,9⟩
private def box117457a1 := curve117457a1.asBox
private theorem pass117457a1 : window curve117457a1 box117457a1 qs29 0 10=true := by decide +kernel
private theorem no117457a1 {u v:ℤ} : ¬ Parameters curve117457a1 u v := by
  apply misses (b:=box117457a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117457a1
private def shape117457o0 : Shape 117457:=doubleShape curve117457a0 curve117457a1 73 1609 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no117457a0 no117457a1
private def curve117457a2 : Chart := ⟨117457,30288672,26515097,3471359039517907679080099712935963264151,704389687874740177467059770725640967352,14842221982113970547109447295448905596921036,-1671658478785026831236823725696684019718,-339204035278377797812290403693331358985,312141848098433483,-2230996766303357191222313148974309921960116205190497499033010,400549048572325593,-2862876725933082262877078559732735163461265330094306929778563,208938,20,6⟩
private def box117457a2 := curve117457a2.asBox
private theorem pass117457a2 : window curve117457a2 box117457a2 qs29 0 7=true := by decide +kernel
private theorem no117457a2 {u v:ℤ} : ¬ Parameters curve117457a2 u v := by
  apply misses (b:=box117457a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117457a2
private def curve117457a3 : Chart := ⟨117457,30288672,26515097,333773424829362000251558454834825269376654438267216480359,67727525692381480619624397888414039373923912126488742456,1427089277326919245220026217296177474854125912523114397417908,141657732748329788029417150519403301577161021357659583971,28744432661593437709406494180748730305640623077693736303,42510289387299167958832923,25747421100391566803303424988249098446748653752024934493852293269258482203512106289458,-405306472620273276237929962,-245484012827876730849432434326310609211254077233746355691457270938389359164826747664239,208938,38,3⟩
private def box117457a3 := curve117457a3.asBox
private theorem pass117457a3 : window curve117457a3 box117457a3 qs29 0 4=true := by decide +kernel
private theorem no117457a3 {u v:ℤ} : ¬ Parameters curve117457a3 u v := by
  apply misses (b:=box117457a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117457a3
private def shape117457o1 : Shape 117457:=doubleShape curve117457a2 curve117457a3 73 1609 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no117457a2 no117457a3
theorem viaConic117457 : PowerfulEuclid.Cube.Primitive.SquareGoal 117457:=squareGoal (by decide +kernel) (clearNorm 117457 73 (by norm_num) (by decide) (by decide) [shape117457o0,shape117457o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,0,3,11,7,3,173,0,3,13,5,3,251,59,3,5,0,3,7,0,3,0,13,3,0,5,3,0,79,3,5]
private def accepted : List ℕ:=[117041,117137,117281,117329,117361,117409,117457]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7313+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7313 {b : ℕ} (lo : 117009≤b) (hi : b<117521) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7313,by omega⟩
  have eq : 16*(7313+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic117041
  · exact viaConic117137
  · exact viaConic117281
  · exact viaConic117329
  · exact viaConic117361
  · exact viaConic117409
  · exact viaConic117457
#print axioms conicRange7313
end PrimeQuartic191889.AllSmall
