import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve26401a0 : Chart := ⟨26401,1812151,3888180,1401477400595265658243263918810221,196127833722218220100122685709895,1162811970272461706107907380931717996,-446172636472162152609164930002114,-62439018010742186802246962113249,-516452886036088,191186417469652885577818678468989842221557642469033,-22674604294849,8393943532675436667492728890211783771713733714307,640048,44,43⟩
private def box26401a0 := curve26401a0.asBox
private theorem pass26401a0 : window curve26401a0 box26401a0 qs29 0 44=true := by decide +kernel
private theorem no26401a0 {u v:ℤ} : ¬ Parameters curve26401a0 u v := by
  apply misses (b:=box26401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤43 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26401a0
private def curve26401a1 : Chart := ⟨26401,1812151,3888180,14254260604859989746701210437678521267180803193707,1994792960484961740004545429751007463019930172855,11826822791043836182272813697163803154922828422433732,-4242205515599659744210696654132394158522499284267,-593669635629044866933609138896517587642482095412,-27559275867322461988367,97002494211945161803610954866523103793738444940922761685013864211021625110,7311403353169649454347,-25734506409436384367463504627110540622337869415353958383072660455370423807,640048,84,23⟩
private def box26401a1 := curve26401a1.asBox
private theorem pass26401a1 : window curve26401a1 box26401a1 qs29 0 24=true := by decide +kernel
private theorem no26401a1 {u v:ℤ} : ¬ Parameters curve26401a1 u v := by
  apply misses (b:=box26401a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26401a1
private def shape26401o0 : Shape 26401:=doubleShape curve26401a0 curve26401a1 17 1553 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no26401a0 no26401a1
private def shape26401o1 : Shape 26401:=badShape 26401 17 2194676 3685815 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic26401 : PowerfulEuclid.Cube.Primitive.SquareGoal 26401:=squareGoal (by decide +kernel) (clearNorm 26401 17 (by norm_num) (by decide) (by decide) [shape26401o0,shape26401o1] (by decide +kernel))
private def curve26417a0 : Chart := ⟨26417,4233463,716312,715124118065559836,4783202545201699,1469695993146987477857,1447310433577577,9680527861809,-2637063,-7843831997751065904477062,-31589048,-93960282890812359396680825,639758,47,15⟩
private def box26417a0 := curve26417a0.asBox
private theorem pass26417a0 : window curve26417a0 box26417a0 qs29 0 16=true := by decide +kernel
private theorem no26417a0 {u v:ℤ} : ¬ Parameters curve26417a0 u v := by
  apply misses (b:=box26417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26417a0
private def shape26417o0 : Shape 26417:=primeShape curve26417a0 (by
  constructor
  · change Nat.Prime 26417;norm_num
  · decide +kernel) no26417a0
theorem viaConic26417 : PowerfulEuclid.Cube.Primitive.SquareGoal 26417:=squareGoal (by decide +kernel) (clearNorm 26417 26417 (by norm_num) (by decide) (by decide) [shape26417o0] (by decide +kernel))
private def curve26449a0 : Chart := ⟨26449,4108465,1273932,12370252536146251,728042390092160,24567587094732855885,3509528062842899,206550771013091,490105,3416030905799014892925527,2567043,17892284764519889794595492,639177,30,27⟩
private def box26449a0 := curve26449a0.asBox
private theorem pass26449a0 : window curve26449a0 box26449a0 qs29 0 28=true := by decide +kernel
private theorem no26449a0 {u v:ℤ} : ¬ Parameters curve26449a0 u v := by
  apply misses (b:=box26449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26449a0
private def shape26449o0 : Shape 26449:=primeShape curve26449a0 (by
  constructor
  · change Nat.Prime 26449;norm_num
  · decide +kernel) no26449a0
theorem viaConic26449 : PowerfulEuclid.Cube.Primitive.SquareGoal 26449:=squareGoal (by decide +kernel) (clearNorm 26449 26449 (by norm_num) (by decide) (by decide) [shape26449o0] (by decide +kernel))
private def curve26497a0 : Chart := ⟨26497,3895073,1852488,777053445971,186749444336,1295532706773123,-94884903446,-22803712005,969,-153291610816890806,55421,-8767362603800727925,638308,108,10⟩
private def box26497a0 := curve26497a0.asBox
private theorem pass26497a0 : window curve26497a0 box26497a0 qs29 0 11=true := by decide +kernel
private theorem no26497a0 {u v:ℤ} : ¬ Parameters curve26497a0 u v := by
  apply misses (b:=box26497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26497a0
private def shape26497o0 : Shape 26497:=primeShape curve26497a0 (by
  constructor
  · change Nat.Prime 26497;norm_num
  · decide +kernel) no26497a0
theorem viaConic26497 : PowerfulEuclid.Cube.Primitive.SquareGoal 26497:=squareGoal (by decide +kernel) (clearNorm 26497 26497 (by norm_num) (by decide) (by decide) [shape26497o0] (by decide +kernel))
private def curve26513a0 : Chart := ⟨26513,4273544,611431,8058542165707510373805,2040184810078102474924,15480032582633750952123296,2554606450466643214811,646750884812426991193,-1660697797,-8149481942592738522774126813206761,240850692,1181917847341472295206041152264263,638019,35,26⟩
private def box26513a0 := curve26513a0.asBox
private theorem pass26513a0 : window curve26513a0 box26513a0 qs29 0 27=true := by decide +kernel
private theorem no26513a0 {u v:ℤ} : ¬ Parameters curve26513a0 u v := by
  apply misses (b:=box26513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26513a0
private def shape26513o0 : Shape 26513:=primeShape curve26513a0 (by
  constructor
  · change Nat.Prime 26513;norm_num
  · decide +kernel) no26513a0
theorem viaConic26513 : PowerfulEuclid.Cube.Primitive.SquareGoal 26513:=squareGoal (by decide +kernel) (clearNorm 26513 26513 (by norm_num) (by decide) (by decide) [shape26513o0] (by decide +kernel))
private def curve26561a0 : Chart := ⟨26561,2351009,3634720,38128795,5745664,41805995531,17330856,2611603,-63,-1197143061419,-86,-1634195290191,637154,47,32⟩
private def box26561a0 := curve26561a0.asBox
private theorem pass26561a0 : window curve26561a0 box26561a0 qs29 0 33=true := by decide +kernel
private theorem no26561a0 {u v:ℤ} : ¬ Parameters curve26561a0 u v := by
  apply misses (b:=box26561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26561a0
private def shape26561o0 : Shape 26561:=primeShape curve26561a0 (by
  constructor
  · change Nat.Prime 26561;norm_num
  · decide +kernel) no26561a0
theorem viaConic26561 : PowerfulEuclid.Cube.Primitive.SquareGoal 26561:=squareGoal (by decide +kernel) (clearNorm 26561 26561 (by norm_num) (by decide) (by decide) [shape26561o0] (by decide +kernel))
private def curve26641a0 : Chart := ⟨26641,3992300,1723311,1991889,159692,3826459858,422359,33861,2,1622720703,39,31643053708,635719,40,22⟩
private def box26641a0 := curve26641a0.asBox
private theorem pass26641a0 : window curve26641a0 box26641a0 qs29 0 23=true := by decide +kernel
private theorem no26641a0 {u v:ℤ} : ¬ Parameters curve26641a0 u v := by
  apply misses (b:=box26641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26641a0
private def shape26641o0 : Shape 26641:=primeShape curve26641a0 (by
  constructor
  · change Nat.Prime 26641;norm_num
  · decide +kernel) no26641a0
theorem viaConic26641 : PowerfulEuclid.Cube.Primitive.SquareGoal 26641:=squareGoal (by decide +kernel) (clearNorm 26641 26641 (by norm_num) (by decide) (by decide) [shape26641o0] (by decide +kernel))
private def curve26737a0 : Chart := ⟨26737,3459743,2672748,1404,49,2538473,659,23,0,1,1,1191490,634006,41,23⟩
private def box26737a0 := curve26737a0.asBox
private theorem pass26737a0 : window curve26737a0 box26737a0 qs29 0 24=true := by decide +kernel
private theorem no26737a0 {u v:ℤ} : ¬ Parameters curve26737a0 u v := by
  apply misses (b:=box26737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26737a0
private def shape26737o0 : Shape 26737:=primeShape curve26737a0 (by
  constructor
  · change Nat.Prime 26737;norm_num
  · decide +kernel) no26737a0
theorem viaConic26737 : PowerfulEuclid.Cube.Primitive.SquareGoal 26737:=squareGoal (by decide +kernel) (clearNorm 26737 26737 (by norm_num) (by decide) (by decide) [shape26737o0] (by decide +kernel))
private def curve26801a0 : Chart := ⟨26801,4354724,536065,4594568895,3048845888,6035792587462,269675698,178950335,-710,-251529947097463,-1073,-380129060895180,632870,43,38⟩
private def box26801a0 := curve26801a0.asBox
private theorem pass26801a0 : window curve26801a0 box26801a0 qs29 0 39=true := by decide +kernel
private theorem no26801a0 {u v:ℤ} : ¬ Parameters curve26801a0 u v := by
  apply misses (b:=box26801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26801a0
private def shape26801o0 : Shape 26801:=primeShape curve26801a0 (by
  constructor
  · change Nat.Prime 26801;norm_num
  · decide +kernel) no26801a0
theorem viaConic26801 : PowerfulEuclid.Cube.Primitive.SquareGoal 26801:=squareGoal (by decide +kernel) (clearNorm 26801 26801 (by norm_num) (by decide) (by decide) [shape26801o0] (by decide +kernel))
private def curve26833a0 : Chart := ⟨26833,4157711,1425996,6262382957934877791948,644018675313987616375,12240424242007106039693513,1837490823914415832313,188966151426358626512,-246227374,-884338149713679433168306901628141,3499973723,12570333817735139350243847347769056,632304,66,13⟩
private def box26833a0 := curve26833a0.asBox
private theorem pass26833a0 : window curve26833a0 box26833a0 qs29 0 14=true := by decide +kernel
private theorem no26833a0 {u v:ℤ} : ¬ Parameters curve26833a0 u v := by
  apply misses (b:=box26833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26833a0
private def shape26833o0 : Shape 26833:=primeShape curve26833a0 (by
  constructor
  · change Nat.Prime 26833;norm_num
  · decide +kernel) no26833a0
theorem viaConic26833 : PowerfulEuclid.Cube.Primitive.SquareGoal 26833:=squareGoal (by decide +kernel) (clearNorm 26833 26833 (by norm_num) (by decide) (by decide) [shape26833o0] (by decide +kernel))
private def curve26849a0 : Chart := ⟨26849,4395760,178607,805082069,95560,1687932373720,-177352267,-21051,-319,118615738209910,547,-203394384955551,632022,29,21⟩
private def box26849a0 := curve26849a0.asBox
private theorem pass26849a0 : window curve26849a0 box26849a0 qs29 0 22=true := by decide +kernel
private theorem no26849a0 {u v:ℤ} : ¬ Parameters curve26849a0 u v := by
  apply misses (b:=box26849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26849a0
private def shape26849o0 : Shape 26849:=primeShape curve26849a0 (by
  constructor
  · change Nat.Prime 26849;norm_num
  · decide +kernel) no26849a0
theorem viaConic26849 : PowerfulEuclid.Cube.Primitive.SquareGoal 26849:=squareGoal (by decide +kernel) (clearNorm 26849 26849 (by norm_num) (by decide) (by decide) [shape26849o0] (by decide +kernel))
private def curve26881a0 : Chart := ⟨26881,2969720,3256479,7071351176535803,2104007867552620,6200842439588988240,-2980210889374909,-886731121347393,-874681,2285835539208224487074284,255987,-668980099230800442415789,631457,60,33⟩
private def box26881a0 := curve26881a0.asBox
private theorem pass26881a0 : window curve26881a0 box26881a0 qs29 0 34=true := by decide +kernel
private theorem no26881a0 {u v:ℤ} : ¬ Parameters curve26881a0 u v := by
  apply misses (b:=box26881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26881a0
private def shape26881o0 : Shape 26881:=primeShape curve26881a0 (by
  constructor
  · change Nat.Prime 26881;norm_num
  · decide +kernel) no26881a0
theorem viaConic26881 : PowerfulEuclid.Cube.Primitive.SquareGoal 26881:=squareGoal (by decide +kernel) (clearNorm 26881 26881 (by norm_num) (by decide) (by decide) [shape26881o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,0,3,0,5,3,0,0,3,5,0,3,7,11,3,0,19,3,13,5,3,0,31,3,5,0,3,0,0,3,0]
private def accepted : List ℕ:=[26401,26417,26449,26497,26513,26561,26641,26737,26801,26833,26849,26881]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1649+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1649 {b : ℕ} (lo : 26385≤b) (hi : b<26897) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1649,by omega⟩
  have eq : 16*(1649+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic26401
  · exact viaConic26417
  · exact viaConic26449
  · exact viaConic26497
  · exact viaConic26513
  · exact viaConic26561
  · exact viaConic26641
  · exact viaConic26737
  · exact viaConic26801
  · exact viaConic26833
  · exact viaConic26849
  · exact viaConic26881
#print axioms conicRange1649
end PrimeQuartic191889.AllSmall
