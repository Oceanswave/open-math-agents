import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve104801a0 : Chart := ⟨104801,30463040,14935151,3472118794242617377599,9556497796736925208,19137831104568352153020764,523006126697040786935,1439497665157056919,443853137,1279511554156526351677663224765119,482811780,1391819048905086112910357931725933,227590,13,8⟩
private def box104801a0 := curve104801a0.asBox
private theorem pass104801a0 : window curve104801a0 box104801a0 qs29 0 9=true := by decide +kernel
private theorem no104801a0 {u v:ℤ} : ¬ Parameters curve104801a0 u v := by
  apply misses (b:=box104801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104801a0
private def shape104801o0 : Shape 104801:=primeShape curve104801a0 (by
  constructor
  · change Nat.Prime 104801;norm_num
  · decide +kernel) no104801a0
theorem viaConic104801 : PowerfulEuclid.Cube.Primitive.SquareGoal 104801:=squareGoal (by decide +kernel) (clearNorm 104801 104801 (by norm_num) (by decide) (by decide) [shape104801o0] (by decide +kernel))
private def curve104849a0 : Chart := ⟨104849,11478220,31951343,17024805997293901,1402130123237714,42177090984245115236,-7538644658260292,-620868206393187,-305208,5700115249690137736632277,-1582909,29562671128449340235363624,227512,48,4⟩
private def box104849a0 := curve104849a0.asBox
private theorem pass104849a0 : window curve104849a0 box104849a0 qs29 0 5=true := by decide +kernel
private theorem no104849a0 {u v:ℤ} : ¬ Parameters curve104849a0 u v := by
  apply misses (b:=box104849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104849a0
private def shape104849o0 : Shape 104849:=primeShape curve104849a0 (by
  constructor
  · change Nat.Prime 104849;norm_num
  · decide +kernel) no104849a0
theorem viaConic104849 : PowerfulEuclid.Cube.Primitive.SquareGoal 104849:=squareGoal (by decide +kernel) (clearNorm 104849 104849 (by norm_num) (by decide) (by decide) [shape104849o0] (by decide +kernel))
private def curve104977a0 : Chart := ⟨104977,34011252,314927,492595029357649135470762259195148727085259,4560368860608724726305977151841941858456,2872403765525108442844623889541960578617533418,64999162079417078736606813660166212110877,601752224538621820107029054703607744907,1021174476052605307,387046524010463951492620078716812802525800198953397423619040248,1616898589727308199,612838445835907614406964330770531754522262421597147040049811493,227304,80,0⟩
private def box104977a0 := curve104977a0.asBox
private theorem pass104977a0 : window curve104977a0 box104977a0 qs29 0 1=true := by decide +kernel
private theorem no104977a0 {u v:ℤ} : ¬ Parameters curve104977a0 u v := by
  apply misses (b:=box104977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104977a0
private def curve104977a1 : Chart := ⟨104977,34011252,314927,67549143269638584105122217938504774168337394416901527029633375011,625359557381968125735068066030844427547813816256281554019980152,393890319475453684281923093043160327202841039249395746352578377496086,30525171087078016670679029343595046542395649048393588858499248138,282597329233693099422828539226194478704793820436753950223802907,2239681664175935492101771858094,398657430734064211096636448746897270115779641091787140125859838693643732388892057056461137202962429,-2893489713836090735712339998747,-515033539642679299446754222208974222603855643000039899254367308022895290245499221662197628911417473,227304,9,8⟩
private def box104977a1 := curve104977a1.asBox
private theorem pass104977a1 : window curve104977a1 box104977a1 qs29 0 9=true := by decide +kernel
private theorem no104977a1 {u v:ℤ} : ¬ Parameters curve104977a1 u v := by
  apply misses (b:=box104977a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104977a1
private def shape104977o0 : Shape 104977:=doubleShape curve104977a0 curve104977a1 113 929 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no104977a0 no104977a1
private def curve104977a2 : Chart := ⟨104977,31211793,13516228,400336807773524939622758614620173423535798479,223635759643348575920764258482403016928985259,1010495277276843670619482043464430805937574688608,-156482790392655273963346875422669485856470362,-87414264741725925582597890749364948737280083,-90683110756003147249,35818035095221544569974200569346487569523543027913046235082920143566,150592379123918091369,-59481011133887830442324363113954964154339757161106340386483029976397,227304,22,12⟩
private def box104977a2 := curve104977a2.asBox
private theorem pass104977a2 : window curve104977a2 box104977a2 qs29 0 13=true := by decide +kernel
private theorem no104977a2 {u v:ℤ} : ¬ Parameters curve104977a2 u v := by
  apply misses (b:=box104977a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104977a2
private def curve104977a3 : Chart := ⟨104977,31211793,13516228,45513118910012621191081680156920914719086084409773678740259737523431,25424494384580119451564632818947875898647605854167938965285903606917,114880247880491652248020877371467181543336945662646634913798029567232728,2037702964198736469891872442227925958708338662808656361376811408408,1138299655383882652643408633486116244533041029746841011599123610527,-7220615397130520628329365261982,-37138457045198779220454272089729883254315558713047215980949881414227567075376089923975171771983758743,63001765639557031672546935549791,324042791131930849017566345700844390528339351077691996597612115529402765952535520107919667491975395516,227304,18,15⟩
private def box104977a3 := curve104977a3.asBox
private theorem pass104977a3 : window curve104977a3 box104977a3 qs29 0 16=true := by decide +kernel
private theorem no104977a3 {u v:ℤ} : ¬ Parameters curve104977a3 u v := by
  apply misses (b:=box104977a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104977a3
private def shape104977o1 : Shape 104977:=doubleShape curve104977a2 curve104977a3 113 929 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no104977a2 no104977a3
theorem viaConic104977 : PowerfulEuclid.Cube.Primitive.SquareGoal 104977:=squareGoal (by decide +kernel) (clearNorm 104977 113 (by norm_num) (by decide) (by decide) [shape104977o0,shape104977o1] (by decide +kernel))
private def curve105137a0 : Chart := ⟨105137,31244393,13636352,10400460243997247,184791106934608,57673303878015781459,-4755614103036276,-84495798612481,-638101,16827449831594533597685215,579420,-15279965054783654401373399,227044,20,5⟩
private def box105137a0 := curve105137a0.asBox
private theorem pass105137a0 : window curve105137a0 box105137a0 qs29 0 6=true := by decide +kernel
private theorem no105137a0 {u v:ℤ} : ¬ Parameters curve105137a0 u v := by
  apply misses (b:=box105137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass105137a0
private def shape105137o0 : Shape 105137:=primeShape curve105137a0 (by
  constructor
  · change Nat.Prime 105137;norm_num
  · decide +kernel) no105137a0
theorem viaConic105137 : PowerfulEuclid.Cube.Primitive.SquareGoal 105137:=squareGoal (by decide +kernel) (clearNorm 105137 105137 (by norm_num) (by decide) (by decide) [shape105137o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,61,11,3,5,0,3,79,0,3,7,13,3,11,5,3,0,7,3,5,23,3,179,19,3,31,0,3,251,5,3,7]
private def accepted : List ℕ:=[104801,104849,104977,105137]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6545+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6545 {b : ℕ} (lo : 104721≤b) (hi : b<105233) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6545,by omega⟩
  have eq : 16*(6545+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic104801
  · exact viaConic104849
  · exact viaConic104977
  · exact viaConic105137
#print axioms conicRange6545
end PrimeQuartic191889.AllSmall
