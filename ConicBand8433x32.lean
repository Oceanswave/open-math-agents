import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape134929o0 : Shape 134929:=badShape 134929 17 27993383 40900680 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape134929o1 : Shape 134929:=badShape 134929 17 31971808 37872135 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic134929 : PowerfulEuclid.Cube.Primitive.SquareGoal 134929:=squareGoal (by decide +kernel) (clearNorm 134929 17 (by norm_num) (by decide) (by decide) [shape134929o0,shape134929o1] (by decide +kernel))
private def curve135089a0 : Chart := ⟨135089,48990463,8073340,232982499869070361,51471196151859,1630659370202353419380,60973982538070967,13470556016614,3029368,1292815484312884225126030173,-5036533,-2149394807647279473813244256,188132,13,4⟩
private def box135089a0 := curve135089a0.asBox
private theorem pass135089a0 : window curve135089a0 box135089a0 qs29 0 5=true := by decide +kernel
private theorem no135089a0 {u v:ℤ} : ¬ Parameters curve135089a0 u v := by
  apply misses (b:=box135089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135089a0
private def shape135089o0 : Shape 135089:=primeShape curve135089a0 (by
  constructor
  · change Nat.Prime 135089;norm_num
  · decide +kernel) no135089a0
theorem viaConic135089 : PowerfulEuclid.Cube.Primitive.SquareGoal 135089:=squareGoal (by decide +kernel) (clearNorm 135089 135089 (by norm_num) (by decide) (by decide) [shape135089o0] (by decide +kernel))
private def curve135137a0 : Chart := ⟨135137,49342412,5761897,713599495915426411292431943150701255084007559,392026861881823979820737748906094918590374668,3784095316711614390399868625480606242102156863734,193894400063423504342003625191106847134694382,106518871759869533455375876546231830894007503,186488254851849075076,191745104088493186121215083165376060806036044706085839525617961959285,124976295787540915853,128499206898652259748965930104441624101356335933052125484396396259804,188082,14,7⟩
private def box135137a0 := curve135137a0.asBox
private theorem pass135137a0 : window curve135137a0 box135137a0 qs29 0 8=true := by decide +kernel
private theorem no135137a0 {u v:ℤ} : ¬ Parameters curve135137a0 u v := by
  apply misses (b:=box135137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135137a0
private def curve135137a1 : Chart := ⟨135137,49342412,5761897,40839438303995774271531874229923935401455581883324417242563929476136571,22435773751204130695448441678927057616990898872870308609177240431780874,216564512878522217437236361386608828646007723208539415516324161206710714152,-9359360038543482688416911385064147885263688021289516062409332216599709,-5141708431878154494174569954560446545568385524704490690924625076260115,-1086609635489112579299961440246591,53929604904780331115120596215632648936998700383796000204043035879387964110304594047916148211744969504626455,-1343577317284291446262566657519578,66683187332082636444537605150394407835770331802077879974138236236631222069505645921265682658784921316383401,188082,19,5⟩
private def box135137a1 := curve135137a1.asBox
private theorem pass135137a1 : window curve135137a1 box135137a1 qs29 0 6=true := by decide +kernel
private theorem no135137a1 {u v:ℤ} : ¬ Parameters curve135137a1 u v := by
  apply misses (b:=box135137a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135137a1
private def shape135137o0 : Shape 135137:=doubleShape curve135137a0 curve135137a1 337 401 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no135137a0 no135137a1
private def curve135137a2 : Chart := ⟨135137,48843628,9064937,270046777390303840479999468751884994080649669,67020269302010782392478343360119727511275364,1736207695016282187139157615871137394771491269094,17491775088132832011011711965805997131649341,4341112633543902122118808912490790981468625,-22429598926028568209,-2522423884589901385676426347667113394659934318200714996569951843549,-246284450755025015265,-27697052588250512487377069267564653688753261150854251191454652725854,188082,11,6⟩
private def box135137a2 := curve135137a2.asBox
private theorem pass135137a2 : window curve135137a2 box135137a2 qs29 0 7=true := by decide +kernel
private theorem no135137a2 {u v:ℤ} : ¬ Parameters curve135137a2 u v := by
  apply misses (b:=box135137a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135137a2
private def curve135137a3 : Chart := ⟨135137,48843628,9064937,323551690793846518520789652444573630389927364355855428352235592484770397,80299130616113435113858595322108629882333274215786550721886645827081428,2080206032156764862928866771957415116386767898872056086528787252110750011854,51677157769890230122226186311676793347858513855268218703575330846094296,12825248514240917680412584590556505199247457662829098744681059411390037,4704789034648826891711790422034740,1563152866967782950339436786708645676812505271452976498137944368034807393016370638970614845429039075974380537,-3073790303295891953579423724972133,-1021258145619144217180440171169514292539441740164850499090426597267031413664503486049770185350812771823535883,188082,9,8⟩
private def box135137a3 := curve135137a3.asBox
private theorem pass135137a3 : window curve135137a3 box135137a3 qs29 0 9=true := by decide +kernel
private theorem no135137a3 {u v:ℤ} : ¬ Parameters curve135137a3 u v := by
  apply misses (b:=box135137a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135137a3
private def shape135137o1 : Shape 135137:=doubleShape curve135137a2 curve135137a3 337 401 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no135137a2 no135137a3
theorem viaConic135137 : PowerfulEuclid.Cube.Primitive.SquareGoal 135137:=squareGoal (by decide +kernel) (clearNorm 135137 337 (by norm_num) (by decide) (by decide) [shape135137o0,shape135137o1] (by decide +kernel))
private def curve135281a0 : Chart := ⟨135281,39375479,30419440,9910753609340,1426408055657,54105438030010627,-3837981310793,-552382560900,-8129,170323360507831993386,63018,-1320388428156299244581,187932,21,4⟩
private def box135281a0 := curve135281a0.asBox
private theorem pass135281a0 : window curve135281a0 box135281a0 qs29 0 5=true := by decide +kernel
private theorem no135281a0 {u v:ℤ} : ¬ Parameters curve135281a0 u v := by
  apply misses (b:=box135281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135281a0
private def shape135281o0 : Shape 135281:=primeShape curve135281a0 (by
  constructor
  · change Nat.Prime 135281;norm_num
  · decide +kernel) no135281a0
theorem viaConic135281 : PowerfulEuclid.Cube.Primitive.SquareGoal 135281:=squareGoal (by decide +kernel) (clearNorm 135281 135281 (by norm_num) (by decide) (by decide) [shape135281o0] (by decide +kernel))
private def curve135329a0 : Chart := ⟨135329,47662792,14375855,572631286618439,312168326049954,2417575161897550670,266171481795480,145102630359239,154732,173878775782841882853633,-102895,-115627385635650773829748,187882,12,12⟩
private def box135329a0 := curve135329a0.asBox
private theorem pass135329a0 : window curve135329a0 box135329a0 qs29 0 13=true := by decide +kernel
private theorem no135329a0 {u v:ℤ} : ¬ Parameters curve135329a0 u v := by
  apply misses (b:=box135329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135329a0
private def shape135329o0 : Shape 135329:=primeShape curve135329a0 (by
  constructor
  · change Nat.Prime 135329;norm_num
  · decide +kernel) no135329a0
theorem viaConic135329 : PowerfulEuclid.Cube.Primitive.SquareGoal 135329:=squareGoal (by decide +kernel) (clearNorm 135329 135329 (by norm_num) (by decide) (by decide) [shape135329o0] (by decide +kernel))
private def curve135409a0 : Chart := ⟨135409,24106185,43608448,4223017236332256973,56562855342995205,20223659710204321830060,-1649916553241501834,-22098889515796853,8066513,-63735986602229160394988391298,17479701,-138112464301113958061610881723,187798,11,9⟩
private def box135409a0 := curve135409a0.asBox
private theorem pass135409a0 : window curve135409a0 box135409a0 qs29 0 10=true := by decide +kernel
private theorem no135409a0 {u v:ℤ} : ¬ Parameters curve135409a0 u v := by
  apply misses (b:=box135409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135409a0
private def shape135409o0 : Shape 135409:=primeShape curve135409a0 (by
  constructor
  · change Nat.Prime 135409;norm_num
  · decide +kernel) no135409a0
theorem viaConic135409 : PowerfulEuclid.Cube.Primitive.SquareGoal 135409:=squareGoal (by decide +kernel) (clearNorm 135409 135409 (by norm_num) (by decide) (by decide) [shape135409o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,43,61,3,5,83,3,293,0,3,7,0,3,29,5,3,23,7,3,5,0,3,47,0,3,223,11,3,0,5]
private def accepted : List ℕ:=[134929,135089,135137,135281,135329,135409]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8433+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8433 {b : ℕ} (lo : 134929≤b) (hi : b<135441) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8433,by omega⟩
  have eq : 16*(8433+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic134929
  · exact viaConic135089
  · exact viaConic135137
  · exact viaConic135281
  · exact viaConic135329
  · exact viaConic135409
#print axioms conicRange8433
end PrimeQuartic191889.AllSmall
