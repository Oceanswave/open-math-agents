import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve141073a0 : Chart := ⟨141073,52935129,2334376,2097137212355573965,340891124880753792,14943854481998652770847,-273271374300798733,-44420453575602299,-9253752,18019709297626861169697732613,12166141,-23690966009672547781480154466,182114,10,5⟩
private def box141073a0 := curve141073a0.asBox
private theorem pass141073a0 : window curve141073a0 box141073a0 qs29 0 6=true := by decide +kernel
private theorem no141073a0 {u v:ℤ} : ¬ Parameters curve141073a0 u v := by
  apply misses (b:=box141073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141073a0
private def shape141073o0 : Shape 141073:=primeShape curve141073a0 (by
  constructor
  · change Nat.Prime 141073;norm_num
  · decide +kernel) no141073a0
theorem viaConic141073 : PowerfulEuclid.Cube.Primitive.SquareGoal 141073:=squareGoal (by decide +kernel) (clearNorm 141073 141073 (by norm_num) (by decide) (by decide) [shape141073o0] (by decide +kernel))
private def curve141121a0 : Chart := ⟨141121,46311120,25801631,1519701616,7578585,10313012324220,-494361001,-2465324,119,-399225594042720,-499,1674063625439641,182068,9,7⟩
private def box141121a0 := curve141121a0.asBox
private theorem pass141121a0 : window curve141121a0 box141121a0 qs29 0 8=true := by decide +kernel
private theorem no141121a0 {u v:ℤ} : ¬ Parameters curve141121a0 u v := by
  apply misses (b:=box141121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141121a0
private def shape141121o0 : Shape 141121:=primeShape curve141121a0 (by
  constructor
  · change Nat.Prime 141121;norm_num
  · decide +kernel) no141121a0
theorem viaConic141121 : PowerfulEuclid.Cube.Primitive.SquareGoal 141121:=squareGoal (by decide +kernel) (clearNorm 141121 141121 (by norm_num) (by decide) (by decide) [shape141121o0] (by decide +kernel))
private def shape141137o0 : Shape 141137:=badShape 141137 113 17176952 50163257 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve141137a0 : Chart := ⟨141137,35332153,39535288,48617189984149000104540149692281922715416626698441,7232519510558567950094049575617369451827855071552,232079302816630560189656775349907157449010012731821757,20130616495675021843681863037214730016884354927840,2994724224333226923667553856438930886633657227641,-14731780310888483475521,-1415659692187798009745345722850200969658824556183337185807769540641796023180,119512621816353679878954,11484640541920493124246917480240829709701180726913291133741952126925228694201,182052,41,2⟩
private def box141137a0 := curve141137a0.asBox
private theorem pass141137a0 : window curve141137a0 box141137a0 qs29 0 3=true := by decide +kernel
private theorem no141137a0 {u v:ℤ} : ¬ Parameters curve141137a0 u v := by
  apply misses (b:=box141137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141137a0
private def curve141137a1 : Chart := ⟨141137,35332153,39535288,29108621287674198047149909004569546233694706257449029982762641676206198521,4330334012665151100868974544158708970074198209651136116111283990132394176,138953085042539598036382929178883682828770259770927821625371918180518199531693,2125349897279572470705699597780766426683534821202414434603185890246187607,316176944900556048373355407453084897293336967873620856550957666086708873,-16943035385280106334626269483207483,-171896966960906285694074216264492464447930063080159965634981590031538186524178434865780261053850248399055064821,-83280368083023993371268244910024566,-844927863002454567847189312693518349178141142550563682882545844494458821680797043744271700390570662873469224695,182052,22,4⟩
private def box141137a1 := curve141137a1.asBox
private theorem pass141137a1 : window curve141137a1 box141137a1 qs29 0 5=true := by decide +kernel
private theorem no141137a1 {u v:ℤ} : ¬ Parameters curve141137a1 u v := by
  apply misses (b:=box141137a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141137a1
private def shape141137o1 : Shape 141137:=doubleShape curve141137a0 curve141137a1 113 1249 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no141137a0 no141137a1
theorem viaConic141137 : PowerfulEuclid.Cube.Primitive.SquareGoal 141137:=squareGoal (by decide +kernel) (clearNorm 141137 113 (by norm_num) (by decide) (by decide) [shape141137o0,shape141137o1] (by decide +kernel))
private def curve141233a0 : Chart := ⟨141233,52133744,9960599,643992982156528402,19308755058474125,4621051625108391824626,-59367562650181705,-1780009654441162,533483,-227263394717864284181049591,12028452,-5124112361070332296973126257,181960,10,5⟩
private def box141233a0 := curve141233a0.asBox
private theorem pass141233a0 : window curve141233a0 box141233a0 qs29 0 6=true := by decide +kernel
private theorem no141233a0 {u v:ℤ} : ¬ Parameters curve141233a0 u v := by
  apply misses (b:=box141233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141233a0
private def shape141233o0 : Shape 141233:=primeShape curve141233a0 (by
  constructor
  · change Nat.Prime 141233;norm_num
  · decide +kernel) no141233a0
theorem viaConic141233 : PowerfulEuclid.Cube.Primitive.SquareGoal 141233:=squareGoal (by decide +kernel) (clearNorm 141233 141233 (by norm_num) (by decide) (by decide) [shape141233o0] (by decide +kernel))
private def shape141409o0 : Shape 141409:=badShape 141409 41 11790548 51852375 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape141409o1 : Shape 141409:=badShape 141409 41 22666985 48102948 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic141409 : PowerfulEuclid.Cube.Primitive.SquareGoal 141409:=squareGoal (by decide +kernel) (clearNorm 141409 41 (by norm_num) (by decide) (by decide) [shape141409o0,shape141409o1] (by decide +kernel))
private def shape141521o0 : Shape 141521:=badShape 141521 137 12864580 51661519 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape141521o1 : Shape 141521:=badShape 141521 137 36903985 38373244 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic141521 : PowerfulEuclid.Cube.Primitive.SquareGoal 141521:=squareGoal (by decide +kernel) (clearNorm 141521 137 (by norm_num) (by decide) (by decide) [shape141521o0,shape141521o1] (by decide +kernel))
private def curve141553a0 : Chart := ⟨141553,52983711,5390684,270844687306695539153078754199071710171569,205113987659721830620995449059184666914005,1028908178504973422853089948645971248094471656,-43361035403288585636449806059553345884495,-32837841380848932430562125716889606998746,2444685517324923754,-402697507783689301154923106145602662424637313922143039025304605,-3487822872419510673,574526894506737506179819992513897192094041368627043282633739166,181651,18,9⟩
private def box141553a0 := curve141553a0.asBox
private theorem pass141553a0 : window curve141553a0 box141553a0 qs29 0 10=true := by decide +kernel
private theorem no141553a0 {u v:ℤ} : ¬ Parameters curve141553a0 u v := by
  apply misses (b:=box141553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141553a0
private def curve141553a1 : Chart := ⟨141553,52983711,5390684,55081489625924732630157202156522753302844885760130868729895344104256,41713884424904961720779126560918182711475944439729490969666811439785,209248317638866148533536801720562801579187434096314953039850318718506279,27005430434212595676978517499137726391314262453803066467437981647079,20451542099314512211585455745795006967908012403342533348278464799586,56245484847276919063142797984625,5770255807472199501885078520455043033294314144966849976468789465941599865341509390126832859706974140494,-19564742714296053336934659081479,-2007157918104991834075779185917624249399627291343999505119245503128266614819681629364205475027225616305,181651,14,11⟩
private def box141553a1 := curve141553a1.asBox
private theorem pass141553a1 : window curve141553a1 box141553a1 qs29 0 12=true := by decide +kernel
private theorem no141553a1 {u v:ℤ} : ¬ Parameters curve141553a1 u v := by
  apply misses (b:=box141553a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141553a1
private def shape141553o0 : Shape 141553:=doubleShape curve141553a0 curve141553a1 353 401 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no141553a0 no141553a1
private def shape141553o1 : Shape 141553:=badShape 141553 353 20795436 49029409 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic141553 : PowerfulEuclid.Cube.Primitive.SquareGoal 141553:=squareGoal (by decide +kernel) (clearNorm 141553 353 (by norm_num) (by decide) (by decide) [shape141553o0,shape141553o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,13,3,0,0,3,7,5,3,283,0,3,5,7,3,251,31,3,11,37,3,0,5,3,53,23,3,5,0,3,0,19]
private def accepted : List ℕ:=[141073,141121,141137,141233,141409,141521,141553]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8817+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8817 {b : ℕ} (lo : 141073≤b) (hi : b<141585) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8817,by omega⟩
  have eq : 16*(8817+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic141073
  · exact viaConic141121
  · exact viaConic141137
  · exact viaConic141233
  · exact viaConic141409
  · exact viaConic141521
  · exact viaConic141553
#print axioms conicRange8817
end PrimeQuartic191889.AllSmall
