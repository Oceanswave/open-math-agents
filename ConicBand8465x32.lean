import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve135601a0 : Chart := ⟨135601,49753025,4244724,832649921504955639,2507333374142275,5871629152108368766040,75531534261535541,227445810973984,-9224804,-4913394400932115887172586451,-3245043,-1728402696359072359137190498,187599,8,6⟩
private def box135601a0 := curve135601a0.asBox
private theorem pass135601a0 : window curve135601a0 box135601a0 qs29 0 7=true := by decide +kernel
private theorem no135601a0 {u v:ℤ} : ¬ Parameters curve135601a0 u v := by
  apply misses (b:=box135601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135601a0
private def shape135601o0 : Shape 135601:=primeShape curve135601a0 (by
  constructor
  · change Nat.Prime 135601;norm_num
  · decide +kernel) no135601a0
theorem viaConic135601 : PowerfulEuclid.Cube.Primitive.SquareGoal 135601:=squareGoal (by decide +kernel) (clearNorm 135601 135601 (by norm_num) (by decide) (by decide) [shape135601o0] (by decide +kernel))
private def curve135617a0 : Chart := ⟨135617,49942568,61567,99421845922268660331,2384923965985921724,702391778746975492387628,-29307838019530826996,-703034274164052813,68859375,-14257535333401065880172917594229,-97673506,20223585574689880770097967744805,187582,8,6⟩
private def box135617a0 := curve135617a0.asBox
private theorem pass135617a0 : window curve135617a0 box135617a0 qs29 0 7=true := by decide +kernel
private theorem no135617a0 {u v:ℤ} : ¬ Parameters curve135617a0 u v := by
  apply misses (b:=box135617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135617a0
private def shape135617o0 : Shape 135617:=primeShape curve135617a0 (by
  constructor
  · change Nat.Prime 135617;norm_num
  · decide +kernel) no135617a0
theorem viaConic135617 : PowerfulEuclid.Cube.Primitive.SquareGoal 135617:=squareGoal (by decide +kernel) (clearNorm 135617 135617 (by norm_num) (by decide) (by decide) [shape135617o0] (by decide +kernel))
private def curve135649a0 : Chart := ⟨135649,49587632,6090705,183898143,812912,1294266922700,-14691953,-64945,-44,4549657617269,-277,28642162726898,187549,19,3⟩
private def box135649a0 := curve135649a0.asBox
private theorem pass135649a0 : window curve135649a0 box135649a0 qs29 0 4=true := by decide +kernel
private theorem no135649a0 {u v:ℤ} : ¬ Parameters curve135649a0 u v := by
  apply misses (b:=box135649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135649a0
private def shape135649o0 : Shape 135649:=primeShape curve135649a0 (by
  constructor
  · change Nat.Prime 135649;norm_num
  · decide +kernel) no135649a0
theorem viaConic135649 : PowerfulEuclid.Cube.Primitive.SquareGoal 135649:=squareGoal (by decide +kernel) (clearNorm 135649 135649 (by norm_num) (by decide) (by decide) [shape135649o0] (by decide +kernel))
private def curve135697a0 : Chart := ⟨135697,47698937,14949648,283264803,69380272,1734963215167,-6017851,-1473957,-67,2469527631348,-263,9693817418575,187499,14,6⟩
private def box135697a0 := curve135697a0.asBox
private theorem pass135697a0 : window curve135697a0 box135697a0 qs29 0 7=true := by decide +kernel
private theorem no135697a0 {u v:ℤ} : ¬ Parameters curve135697a0 u v := by
  apply misses (b:=box135697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135697a0
private def shape135697o0 : Shape 135697:=primeShape curve135697a0 (by
  constructor
  · change Nat.Prime 135697;norm_num
  · decide +kernel) no135697a0
theorem viaConic135697 : PowerfulEuclid.Cube.Primitive.SquareGoal 135697:=squareGoal (by decide +kernel) (clearNorm 135697 135697 (by norm_num) (by decide) (by decide) [shape135697o0] (by decide +kernel))
private def shape135713o0 : Shape 135713:=badShape 135713 113 6901711 49516976 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve135713a0 : Chart := ⟨135713,48303439,12897376,51297930590622510771950941568827717032487522421620,36766423219895484883558586514031527107655475755981,114735858009565154699130235464834912706009028979152291,-24427868785494029316229567882733481246694015432921,-17508023263061787069961185994680735759003344135525,-22722815986857130077430,1241500938294718332499816196400643433363699186159240895193972326376891956159,56659671478420888217621,-3095700609669876031702630724979382705915210395481915502115210286635022358818,187483,21,13⟩
private def box135713a0 := curve135713a0.asBox
private theorem pass135713a0 : window curve135713a0 box135713a0 qs29 0 14=true := by decide +kernel
private theorem no135713a0 {u v:ℤ} : ¬ Parameters curve135713a0 u v := by
  apply misses (b:=box135713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135713a0
private def curve135713a1 : Chart := ⟨135713,48303439,12897376,134902936955449116356221877996036875082498885500927598031412448775787768244,96688081109798445710549163528447349208023557525172081906491131059838774973,301731552157841488687422414406850463551931153814346339738859184599461765281357,26280596180191882912398213519058034919704918422374615107160247595579118899,18835916195978807298162427853923405688065202341959786711084952540657506962,-12850348967310836286654468969092518,-755352127545169029786970761897451815372564424600550826080000499176632977329997464128599461280949276530602484663,141882462900290223256536801149621835,8339946291397113290639513701513734125438241296377740621060270055809315383657386882294054263214009574146604644117,187483,33,8⟩
private def box135713a1 := curve135713a1.asBox
private theorem pass135713a1 : window curve135713a1 box135713a1 qs29 0 9=true := by decide +kernel
private theorem no135713a1 {u v:ℤ} : ¬ Parameters curve135713a1 u v := by
  apply misses (b:=box135713a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135713a1
private def shape135713o1 : Shape 135713:=doubleShape curve135713a0 curve135713a1 113 1201 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no135713a0 no135713a1
theorem viaConic135713 : PowerfulEuclid.Cube.Primitive.SquareGoal 135713:=squareGoal (by decide +kernel) (clearNorm 135713 113 (by norm_num) (by decide) (by decide) [shape135713o0,shape135713o1] (by decide +kernel))
private def curve135841a0 : Chart := ⟨135841,30222161,39915720,5189261580030496672187,45949722117837468875,28191067598114421007668372,-1951211284769149308333,-17277528786244793002,-574081400,6085324402541791208032586056252401,725817601,-7693744404817228352733782249651650,187350,10,9⟩
private def box135841a0 := curve135841a0.asBox
private theorem pass135841a0 : window curve135841a0 box135841a0 qs29 0 10=true := by decide +kernel
private theorem no135841a0 {u v:ℤ} : ¬ Parameters curve135841a0 u v := by
  apply misses (b:=box135841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135841a0
private def shape135841o0 : Shape 135841:=primeShape curve135841a0 (by
  constructor
  · change Nat.Prime 135841;norm_num
  · decide +kernel) no135841a0
theorem viaConic135841 : PowerfulEuclid.Cube.Primitive.SquareGoal 135841:=squareGoal (by decide +kernel) (clearNorm 135841 135841 (by norm_num) (by decide) (by decide) [shape135841o0] (by decide +kernel))
private def curve135937a0 : Chart := ⟨135937,31885308,38668967,30097377791729,306121476276,167832766001653578,-10585044638862,-107660857159,-4326,255344966576916182969,-70991,4190289995899643260553,187251,11,8⟩
private def box135937a0 := curve135937a0.asBox
private theorem pass135937a0 : window curve135937a0 box135937a0 qs29 0 9=true := by decide +kernel
private theorem no135937a0 {u v:ℤ} : ¬ Parameters curve135937a0 u v := by
  apply misses (b:=box135937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass135937a0
private def shape135937o0 : Shape 135937:=primeShape curve135937a0 (by
  constructor
  · change Nat.Prime 135937;norm_num
  · decide +kernel) no135937a0
theorem viaConic135937 : PowerfulEuclid.Cube.Primitive.SquareGoal 135937:=squareGoal (by decide +kernel) (clearNorm 135937 135937 (by norm_num) (by decide) (by decide) [shape135937o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,13,3,5,53,3,11,7,3,0,0,3,0,5,3,0,0,3,5,349,3,7,67,3,0,103,3,13,5,3,0]
private def accepted : List ℕ:=[135601,135617,135649,135697,135713,135841,135937]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8465+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8465 {b : ℕ} (lo : 135441≤b) (hi : b<135953) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8465,by omega⟩
  have eq : 16*(8465+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic135601
  · exact viaConic135617
  · exact viaConic135649
  · exact viaConic135697
  · exact viaConic135713
  · exact viaConic135841
  · exact viaConic135937
#print axioms conicRange8465
end PrimeQuartic191889.AllSmall
