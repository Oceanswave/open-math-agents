import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve97553a0 : Chart := ⟨97553,24877424,17592199,20896850529524981188765,3615297847947355301842,88770223595257643313349882,-1481072047734465736308,-256235578622914779539,-1194809438,7517290050103371906236604513352257,1386887771,-8725774428933113083280235548433667,240158,15,10⟩
private def box97553a0 := curve97553a0.asBox
private theorem pass97553a0 : window curve97553a0 box97553a0 qs29 0 11=true := by decide +kernel
private theorem no97553a0 {u v:ℤ} : ¬ Parameters curve97553a0 u v := by
  apply misses (b:=box97553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97553a0
private def shape97553o0 : Shape 97553:=primeShape curve97553a0 (by
  constructor
  · change Nat.Prime 97553;norm_num
  · decide +kernel) no97553a0
theorem viaConic97553 : PowerfulEuclid.Cube.Primitive.SquareGoal 97553:=squareGoal (by decide +kernel) (clearNorm 97553 97553 (by norm_num) (by decide) (by decide) [shape97553o0] (by decide +kernel))
private def shape97633o0 : Shape 97633:=badShape 97633 89 1424241 30473416 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve97633a0 : Chart := ⟨97633,30100824,4959631,83395193075457133185726787023349330630574529258253,62352778308476513117574279384499201435404997416900,201832865127346982530183880494150343567488942931871504,-33930024829623344833664068345777593087019164837198,-25368744146780202158985455425364207572812074870483,-64998797623278491038259,5337530469248550287046315983549191640249875066834330762058351784826012132096,28330009627516701585042,-2326385950358263443392373750055568188779232232451314504787987773032572750587,240010,21,16⟩
private def box97633a0 := curve97633a0.asBox
private theorem pass97633a0 : window curve97633a0 box97633a0 qs29 0 17=true := by decide +kernel
private theorem no97633a0 {u v:ℤ} : ¬ Parameters curve97633a0 u v := by
  apply misses (b:=box97633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97633a0
private def curve97633a1 : Chart := ⟨97633,30100824,4959631,52214575191783644693447892484550662752971455685733319371582573496922597,39039706142999391646414228870543267822685780191065543058838858563994820,126369601456881491339060853081676729503102446655050465083747449397367316456,18206238816691306809737941413146001322299594179933769526890155299464997,13612410151040393486599140546436947664399933752645706352984306127800753,-577005340989746462198770742652577,-25424413028367864006849062329869038945367170691484315854902153199414271139577417327324810207727429889840428,-3459450473073183543067471229477909,-152432727100455371541854380715181066063286909693062768205517389997600536806159258686800133740600303121055163,240010,51,6⟩
private def box97633a1 := curve97633a1.asBox
private theorem pass97633a1 : window curve97633a1 box97633a1 qs29 0 7=true := by decide +kernel
private theorem no97633a1 {u v:ℤ} : ¬ Parameters curve97633a1 u v := by
  apply misses (b:=box97633a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97633a1
private def shape97633o1 : Shape 97633:=doubleShape curve97633a0 curve97633a1 89 1097 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no97633a0 no97633a1
theorem viaConic97633 : PowerfulEuclid.Cube.Primitive.SquareGoal 97633:=squareGoal (by decide +kernel) (clearNorm 97633 89 (by norm_num) (by decide) (by decide) [shape97633o0,shape97633o1] (by decide +kernel))
private def curve97649a0 : Chart := ⟨97649,24141665,18662668,1438256474742060248445,4575126767212101632,7049318576949556596286445,-494823329511680873468,-1574044337464855595,-443746044,1076206130479586113608931333871375,268796831,-651906200150113918603602730577196,239981,12,11⟩
private def box97649a0 := curve97649a0.asBox
private theorem pass97649a0 : window curve97649a0 box97649a0 qs29 0 12=true := by decide +kernel
private theorem no97649a0 {u v:ℤ} : ¬ Parameters curve97649a0 u v := by
  apply misses (b:=box97649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97649a0
private def shape97649o0 : Shape 97649:=primeShape curve97649a0 (by
  constructor
  · change Nat.Prime 97649;norm_num
  · decide +kernel) no97649a0
theorem viaConic97649 : PowerfulEuclid.Cube.Primitive.SquareGoal 97649:=squareGoal (by decide +kernel) (clearNorm 97649 97649 (by norm_num) (by decide) (by decide) [shape97649o0] (by decide +kernel))
private def curve97729a0 : Chart := ⟨97729,28913095,9871092,2401160557752510530783,394157651631681695413,11980145075524524815539392,871319596094804837503,143029704826923961780,-49989061,-217316817735158136296554164052825,-2787805717,-12119392818407228018677904470872566,239834,55,2⟩
private def box97729a0 := curve97729a0.asBox
private theorem pass97729a0 : window curve97729a0 box97729a0 qs29 0 3=true := by decide +kernel
private theorem no97729a0 {u v:ℤ} : ¬ Parameters curve97729a0 u v := by
  apply misses (b:=box97729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97729a0
private def shape97729o0 : Shape 97729:=primeShape curve97729a0 (by
  constructor
  · change Nat.Prime 97729;norm_num
  · decide +kernel) no97729a0
theorem viaConic97729 : PowerfulEuclid.Cube.Primitive.SquareGoal 97729:=squareGoal (by decide +kernel) (clearNorm 97729 97729 (by norm_num) (by decide) (by decide) [shape97729o0] (by decide +kernel))
private def curve97777a0 : Chart := ⟨97777,30573972,117343,11446690148,11918907,63292738636842,4519543681,4705991,-1099,-27464154990971358,-570,-14244375200048839,239745,12,7⟩
private def box97777a0 := curve97777a0.asBox
private theorem pass97777a0 : window curve97777a0 box97777a0 qs29 0 8=true := by decide +kernel
private theorem no97777a0 {u v:ℤ} : ¬ Parameters curve97777a0 u v := by
  apply misses (b:=box97777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97777a0
private def shape97777o0 : Shape 97777:=primeShape curve97777a0 (by
  constructor
  · change Nat.Prime 97777;norm_num
  · decide +kernel) no97777a0
theorem viaConic97777 : PowerfulEuclid.Cube.Primitive.SquareGoal 97777:=squareGoal (by decide +kernel) (clearNorm 97777 97777 (by norm_num) (by decide) (by decide) [shape97777o0] (by decide +kernel))
private def curve97841a0 : Chart := ⟨97841,16100215,26026936,127545481039606993,107575534283985,511078734251321503540,-35720712763543142,-30127878535733,-832303,119130869234579322596352841,2906132,-415966338305192310895892571,239628,62,2⟩
private def box97841a0 := curve97841a0.asBox
private theorem pass97841a0 : window curve97841a0 box97841a0 qs29 0 3=true := by decide +kernel
private theorem no97841a0 {u v:ℤ} : ¬ Parameters curve97841a0 u v := by
  apply misses (b:=box97841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97841a0
private def shape97841o0 : Shape 97841:=primeShape curve97841a0 (by
  constructor
  · change Nat.Prime 97841;norm_num
  · decide +kernel) no97841a0
theorem viaConic97841 : PowerfulEuclid.Cube.Primitive.SquareGoal 97841:=squareGoal (by decide +kernel) (clearNorm 97841 97841 (by norm_num) (by decide) (by decide) [shape97841o0] (by decide +kernel))
private def shape97873o0 : Shape 97873:=badShape 97873 97 6704569 29876184 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve97873a0 : Chart := ⟨97873,28063296,12247001,580566963698149690075822725249044440295674585597,35575829923968520396510812380608484756210584320,2986224632230425952682276199212505326765457044301672,-131479428063854819206563982831781455401929425543,-8056761861724341594822191027700650670218399147,4517788189190993942404,-3055299761078636791763619503114675771313089056710399837797148653062191479,-6163935807404181341011,4168560103088507076064213783018229412216653507958851320706349656418946117,239569,23,5⟩
private def box97873a0 := curve97873a0.asBox
private theorem pass97873a0 : window curve97873a0 box97873a0 qs29 0 6=true := by decide +kernel
private theorem no97873a0 {u v:ℤ} : ¬ Parameters curve97873a0 u v := by
  apply misses (b:=box97873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97873a0
private def curve97873a1 : Chart := ⟨97873,28063296,12247001,147550996364025664132935357935452195707745348113484947872325418501,9041591203055240724067524079923540755077431514800880705056618240,758948488983412064911471389159513601064972189351775352394538669645096,-8422797989527356181287401286710837072892007265011413788638277610,-516130003075935482587595916846978737033082857842611526339374899,-473293116915065883450649446881,20504856181072146650503608766828141524620387023249117842882523929943076783231884835921512987381224,10051055542507797349240913569564,-435449916767065557580873452272199093015138579565293911086246078197134580544943834279879311300936577,239569,23,5⟩
private def box97873a1 := curve97873a1.asBox
private theorem pass97873a1 : window curve97873a1 box97873a1 qs29 0 6=true := by decide +kernel
private theorem no97873a1 {u v:ℤ} : ¬ Parameters curve97873a1 u v := by
  apply misses (b:=box97873a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass97873a1
private def shape97873o1 : Shape 97873:=doubleShape curve97873a0 curve97873a1 97 1009 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no97873a0 no97873a1
theorem viaConic97873 : PowerfulEuclid.Cube.Primitive.SquareGoal 97873:=squareGoal (by decide +kernel) (clearNorm 97873 97 (by norm_num) (by decide) (by decide) [shape97873o0,shape97873o1] (by decide +kernel))
private def curve98017a0 : Chart := ⟨98017,28871063,10399212,1729538258743,188601149357,8862890730383124,-454297295120,-49539807273,-14609,34009939682038057657,4499,-10473729798719229338,239305,12,9⟩
private def box98017a0 := curve98017a0.asBox
private theorem pass98017a0 : window curve98017a0 box98017a0 qs29 0 10=true := by decide +kernel
private theorem no98017a0 {u v:ℤ} : ¬ Parameters curve98017a0 u v := by
  apply misses (b:=box98017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98017a0
private def shape98017o0 : Shape 98017:=primeShape curve98017a0 (by
  constructor
  · change Nat.Prime 98017;norm_num
  · decide +kernel) no98017a0
theorem viaConic98017 : PowerfulEuclid.Cube.Primitive.SquareGoal 98017:=squareGoal (by decide +kernel) (clearNorm 98017 98017 (by norm_num) (by decide) (by decide) [shape98017o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,5,7,3,0,0,3,23,151,3,0,5,3,0,19,3,5,0,3,0,11,3,181,7,3,313,5,3,0,13,3]
private def accepted : List ℕ:=[97553,97633,97649,97729,97777,97841,97873,98017]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6097+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6097 {b : ℕ} (lo : 97553≤b) (hi : b<98065) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6097,by omega⟩
  have eq : 16*(6097+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic97553
  · exact viaConic97633
  · exact viaConic97649
  · exact viaConic97729
  · exact viaConic97777
  · exact viaConic97841
  · exact viaConic97873
  · exact viaConic98017
#print axioms conicRange6097
end PrimeQuartic191889.AllSmall
