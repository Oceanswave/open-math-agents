import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve146801a0 : Chart := ⟨146801,52134860,21109151,18821548472405312786736762,5709206850927622552272599,110602248254898393811960964948,-7264804586710178746689209,-2203658863557663446363995,-30581733211,1305553389936941674691295414778261167837,42629417703,-1819876604415961644456044032381220633092,176759,10,8⟩
private def box146801a0 := curve146801a0.asBox
private theorem pass146801a0 : window curve146801a0 box146801a0 qs29 0 9=true := by decide +kernel
private theorem no146801a0 {u v:ℤ} : ¬ Parameters curve146801a0 u v := by
  apply misses (b:=box146801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146801a0
private def shape146801o0 : Shape 146801:=primeShape curve146801a0 (by
  constructor
  · change Nat.Prime 146801;norm_num
  · decide +kernel) no146801a0
theorem viaConic146801 : PowerfulEuclid.Cube.Primitive.SquareGoal 146801:=squareGoal (by decide +kernel) (clearNorm 146801 146801 (by norm_num) (by decide) (by decide) [shape146801o0] (by decide +kernel))
private def curve146833a0 : Chart := ⟨146833,56016431,5279076,3011330715058991280865520,68057983796358315896521,22484216788664495365340883567,-1004649652974711751811081,-22705719256023494610335,-11751634987,88152014650394191380915238978102586206,-16385199943,122909568500280893683794219517638416057,176730,10,5⟩
private def box146833a0 := curve146833a0.asBox
private theorem pass146833a0 : window curve146833a0 box146833a0 qs29 0 6=true := by decide +kernel
private theorem no146833a0 {u v:ℤ} : ¬ Parameters curve146833a0 u v := by
  apply misses (b:=box146833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146833a0
private def shape146833o0 : Shape 146833:=primeShape curve146833a0 (by
  constructor
  · change Nat.Prime 146833;norm_num
  · decide +kernel) no146833a0
theorem viaConic146833 : PowerfulEuclid.Cube.Primitive.SquareGoal 146833:=squareGoal (by decide +kernel) (clearNorm 146833 146833 (by norm_num) (by decide) (by decide) [shape146833o0] (by decide +kernel))
private def curve146849a0 : Chart := ⟨146849,52258232,20876335,470822436532147252,181744241839963,3403043440690004120080,146789764071802233,56662963170565,7174015,7611467465501538902453932259,-3402686,-3610172795055149647977507845,176715,8,7⟩
private def box146849a0 := curve146849a0.asBox
private theorem pass146849a0 : window curve146849a0 box146849a0 qs29 0 8=true := by decide +kernel
private theorem no146849a0 {u v:ℤ} : ¬ Parameters curve146849a0 u v := by
  apply misses (b:=box146849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146849a0
private def shape146849o0 : Shape 146849:=primeShape curve146849a0 (by
  constructor
  · change Nat.Prime 146849;norm_num
  · decide +kernel) no146849a0
theorem viaConic146849 : PowerfulEuclid.Cube.Primitive.SquareGoal 146849:=squareGoal (by decide +kernel) (clearNorm 146849 146849 (by norm_num) (by decide) (by decide) [shape146849o0] (by decide +kernel))
private def curve146897a0 : Chart := ⟨146897,55169543,11232632,8573022978941662319898012086599509042585111,4211678592161345714399788732092367651734929,47592237086996260873692580386443106456880868432,2265816989691122623596881414506048560179545,1113130447996960064503961194971518732990246,-27186474917825787681,-341963583762240128514773501113890016356901673251801016707193630693,-14384527689729618950,-180934992652607869699276006112216850143488792598202653208842301629,176672,10,9⟩
private def box146897a0 := curve146897a0.asBox
private theorem pass146897a0 : window curve146897a0 box146897a0 qs29 0 10=true := by decide +kernel
private theorem no146897a0 {u v:ℤ} : ¬ Parameters curve146897a0 u v := by
  apply misses (b:=box146897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146897a0
private def curve146897a1 : Chart := ⟨146897,55169543,11232632,70637711116113873262545993039506157895266498608952583204999169,34702267377677563548390075994963902112896169911263786845072729,392137837886460937302172904626421635759407914515413673888685891936,25810060163616692420311598251548456464109390485613151431274820,12679737135868932571469659607746466097815797943680121289360549,16305567890977972074001364611,2336291761856263085914540776608241966151100012729168774132547419478660889476219413205950375714,-53680259366660335296120280238,-7691406308027341168352532581052320768139988543175341928351789460702242818701086207411593435103,176672,50,1⟩
private def box146897a1 := curve146897a1.asBox
private theorem pass146897a1 : window curve146897a1 box146897a1 qs29 0 2=true := by decide +kernel
private theorem no146897a1 {u v:ℤ} : ¬ Parameters curve146897a1 u v := by
  apply misses (b:=box146897a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146897a1
private def shape146897o0 : Shape 146897:=doubleShape curve146897a0 curve146897a1 17 8641 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no146897a0 no146897a1
private def shape146897o1 : Shape 146897:=badShape 146897 17 16733977 53757088 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic146897 : PowerfulEuclid.Cube.Primitive.SquareGoal 146897:=squareGoal (by decide +kernel) (clearNorm 146897 17 (by norm_num) (by decide) (by decide) [shape146897o0,shape146897o1] (by decide +kernel))
private def curve146977a0 : Chart := ⟨146977,38270097,41357368,11299771514868330339,958037149447533776,62896333033324456166619,2143929997661563723,181770452692084891,-17231231,-205628150612847387361403854094,-19174307,-228815764102574792794285994389,176600,17,5⟩
private def box146977a0 := curve146977a0.asBox
private theorem pass146977a0 : window curve146977a0 box146977a0 qs29 0 6=true := by decide +kernel
private theorem no146977a0 {u v:ℤ} : ¬ Parameters curve146977a0 u v := by
  apply misses (b:=box146977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146977a0
private def shape146977o0 : Shape 146977:=primeShape curve146977a0 (by
  constructor
  · change Nat.Prime 146977;norm_num
  · decide +kernel) no146977a0
theorem viaConic146977 : PowerfulEuclid.Cube.Primitive.SquareGoal 146977:=squareGoal (by decide +kernel) (clearNorm 146977 146977 (by norm_num) (by decide) (by decide) [shape146977o0] (by decide +kernel))
private def curve147073a0 : Chart := ⟨147073,54033569,16175016,322575714227670903,104465685743513216,1985613490676902995161,-95327515179967985,-30871680056087353,-4387447,2574501821134319516087590385,4628880,-2716171839753785953796712617,176513,9,8⟩
private def box147073a0 := curve147073a0.asBox
private theorem pass147073a0 : window curve147073a0 box147073a0 qs29 0 9=true := by decide +kernel
private theorem no147073a0 {u v:ℤ} : ¬ Parameters curve147073a0 u v := by
  apply misses (b:=box147073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147073a0
private def shape147073o0 : Shape 147073:=primeShape curve147073a0 (by
  constructor
  · change Nat.Prime 147073;norm_num
  · decide +kernel) no147073a0
theorem viaConic147073 : PowerfulEuclid.Cube.Primitive.SquareGoal 147073:=squareGoal (by decide +kernel) (clearNorm 147073 147073 (by norm_num) (by decide) (by decide) [shape147073o0] (by decide +kernel))
private def curve147089a0 : Chart := ⟨147089,55722287,8793340,3139729009548765730443428126838052,2468315908907736424452539272000987,8574260518144954000258729223211984565,1009978281124426724411236729633769,794000199179289293132860337500077,60923195382947,168034793887145352636855823318494583005388244869005,-481483579842469,-1327999846205055630247764398641750226103430679208352,176499,18,12⟩
private def box147089a0 := curve147089a0.asBox
private theorem pass147089a0 : window curve147089a0 box147089a0 qs29 0 13=true := by decide +kernel
private theorem no147089a0 {u v:ℤ} : ¬ Parameters curve147089a0 u v := by
  apply misses (b:=box147089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147089a0
private def shape147089o0 : Shape 147089:=primeShape curve147089a0 (by
  constructor
  · change Nat.Prime 147089;norm_num
  · decide +kernel) no147089a0
theorem viaConic147089 : PowerfulEuclid.Cube.Primitive.SquareGoal 147089:=squareGoal (by decide +kernel) (clearNorm 147089 147089 (by norm_num) (by decide) (by decide) [shape147089o0] (by decide +kernel))
private def curve147137a0 : Chart := ⟨147137,46324487,32240572,3276,121,21700789,731,27,0,1,1,4842269,176456,14,5⟩
private def box147137a0 := curve147137a0.asBox
private theorem pass147137a0 : window curve147137a0 box147137a0 qs29 0 6=true := by decide +kernel
private theorem no147137a0 {u v:ℤ} : ¬ Parameters curve147137a0 u v := by
  apply misses (b:=box147137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147137a0
private def shape147137o0 : Shape 147137:=primeShape curve147137a0 (by
  constructor
  · change Nat.Prime 147137;norm_num
  · decide +kernel) no147137a0
theorem viaConic147137 : PowerfulEuclid.Cube.Primitive.SquareGoal 147137:=squareGoal (by decide +kernel) (clearNorm 147137 147137 (by norm_num) (by decide) (by decide) [shape147137o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,19,101,3,5,0,3,0,0,3,7,0,3,349,5,3,0,7,3,5,19,3,0,0,3,13,0,3,11,5,3]
private def accepted : List ℕ:=[146801,146833,146849,146897,146977,147073,147089,147137]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9169+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9169 {b : ℕ} (lo : 146705≤b) (hi : b<147217) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9169,by omega⟩
  have eq : 16*(9169+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic146801
  · exact viaConic146833
  · exact viaConic146849
  · exact viaConic146897
  · exact viaConic146977
  · exact viaConic147073
  · exact viaConic147089
  · exact viaConic147137
#print axioms conicRange9169
end PrimeQuartic191889.AllSmall
