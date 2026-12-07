import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve110401a0 : Chart := ⟨110401,35946055,7313724,8072355879017381773738529358459961494844122649160,3667897435790592161898363419335537672143294037749,37757822332235197291605676834251506204044384308803225,-2720024917161123153960007454949487599539970590429,-1235918307922301033801738211009220738577708010352,-2519015829516615043652,32048699988085024134949148050281953022908302579423845810132305575529293437,-34338253940113404027191,436875539147585288545869181784224521832861303528866012830726850600097447559,218876,14,10⟩
private def box110401a0 := curve110401a0.asBox
private theorem pass110401a0 : window curve110401a0 box110401a0 qs29 0 11=true := by decide +kernel
private theorem no110401a0 {u v:ℤ} : ¬ Parameters curve110401a0 u v := by
  apply misses (b:=box110401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110401a0
private def curve110401a1 : Chart := ⟨110401,35946055,7313724,3321323756769282774783162935940652783061396298763888175552079299005719107,1509135012561825270294802180997144227688772619840074879872053556248581849,15535235833927551638779901315919284325269621230865136218871333724797449670176,-630029341177026918814378227109772220427118646000606731221719924543824674,-286271200082093868300997937885659508827898085225267319878404439240835675,6311661379387057000571769327130049,-18599921230036278002966982677845520220126715472386388378469222572321639821058119167569231776667685846031092890,24457496251494756248777390547761587,-72074130156502049009827187688152823253772607069434955387604014785376335999190691249026050905339402072086129519,218876,14,10⟩
private def box110401a1 := curve110401a1.asBox
private theorem pass110401a1 : window curve110401a1 box110401a1 qs29 0 11=true := by decide +kernel
private theorem no110401a1 {u v:ℤ} : ¬ Parameters curve110401a1 u v := by
  apply misses (b:=box110401a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110401a1
private def shape110401o0 : Shape 110401:=doubleShape curve110401a0 curve110401a1 113 977 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no110401a0 no110401a1
private def shape110401o1 : Shape 110401:=badShape 110401 113 20716551 30272660 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic110401 : PowerfulEuclid.Cube.Primitive.SquareGoal 110401:=squareGoal (by decide +kernel) (clearNorm 110401 113 (by norm_num) (by decide) (by decide) [shape110401o0,shape110401o1] (by decide +kernel))
private def curve110609a0 : Chart := ⟨110609,17584985,32310952,429191311081426374537220661,38529763198134602915840,1799493456085788576664517769385,159512106681997499057268065,14319869808657269952541,58243712155,38953102011325381305156091031277331066441,-381822804674,-255361173084842287761237311453036927476137,218567,38,3⟩
private def box110609a0 := curve110609a0.asBox
private theorem pass110609a0 : window curve110609a0 box110609a0 qs29 0 4=true := by decide +kernel
private theorem no110609a0 {u v:ℤ} : ¬ Parameters curve110609a0 u v := by
  apply misses (b:=box110609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110609a0
private def shape110609o0 : Shape 110609:=primeShape curve110609a0 (by
  constructor
  · change Nat.Prime 110609;norm_num
  · decide +kernel) no110609a0
theorem viaConic110609 : PowerfulEuclid.Cube.Primitive.SquareGoal 110609:=squareGoal (by decide +kernel) (clearNorm 110609 110609 (by norm_num) (by decide) (by decide) [shape110609o0] (by decide +kernel))
private def curve110641a0 : Chart := ⟨110641,34968105,11473264,57917093499559398914615,5620107206464147396431,329731803142434545472910620,16106908552850102185189,1562967810745207994804,824785941,75632337133707099760773975205259569,-3234233026,-296577075859009677102354839884638173,218520,11,9⟩
private def box110641a0 := curve110641a0.asBox
private theorem pass110641a0 : window curve110641a0 box110641a0 qs29 0 10=true := by decide +kernel
private theorem no110641a0 {u v:ℤ} : ¬ Parameters curve110641a0 u v := by
  apply misses (b:=box110641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110641a0
private def shape110641o0 : Shape 110641:=primeShape curve110641a0 (by
  constructor
  · change Nat.Prime 110641;norm_num
  · decide +kernel) no110641a0
theorem viaConic110641 : PowerfulEuclid.Cube.Primitive.SquareGoal 110641:=squareGoal (by decide +kernel) (clearNorm 110641 110641 (by norm_num) (by decide) (by decide) [shape110641o0] (by decide +kernel))
private def curve110753a0 : Chart := ⟨110753,36067484,7593289,170861845687165557,7146227468997836,1016150013353958990386,-2345134777089092,-98084311890323,741801,-10345892352759456231713369,7391665,-103091490032582493211774586,218354,13,6⟩
private def box110753a0 := curve110753a0.asBox
private theorem pass110753a0 : window curve110753a0 box110753a0 qs29 0 7=true := by decide +kernel
private theorem no110753a0 {u v:ℤ} : ¬ Parameters curve110753a0 u v := by
  apply misses (b:=box110753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110753a0
private def shape110753o0 : Shape 110753:=primeShape curve110753a0 (by
  constructor
  · change Nat.Prime 110753;norm_num
  · decide +kernel) no110753a0
theorem viaConic110753 : PowerfulEuclid.Cube.Primitive.SquareGoal 110753:=squareGoal (by decide +kernel) (clearNorm 110753 110753 (by norm_num) (by decide) (by decide) [shape110753o0] (by decide +kernel))
private def curve110833a0 : Chart := ⟨110833,36897481,208224,40703131460819352482201867185954028624280259,19705981391463695800076508030019334132422740,215563082901487938121886114497313894035168320959,2526581180006496105022837022064031007035682,1223216984303943102908732559664677453002659,-627937341723589315,-8402260275383438614537898369307034744400213816185900050569285878,143607616863776323138,1921574804111803244086415261021845392274732158532951315537849304591,218236,20,5⟩
private def box110833a0 := curve110833a0.asBox
private theorem pass110833a0 : window curve110833a0 box110833a0 qs29 0 6=true := by decide +kernel
private theorem no110833a0 {u v:ℤ} : ¬ Parameters curve110833a0 u v := by
  apply misses (b:=box110833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110833a0
private def curve110833a1 : Chart := ⟨110833,36897481,208224,174158664881977010484356651198782717646528028657340778098005145376267,84317036212066295513818226758927410913980137946456007592667388583100,922341288460913560187387742683887280929259080540052214659807458782015847,-84192096253738702276645357147528100957769582636136776867325878098271,-40760693896034149129865889006217933393254891647003057963526650886697,43066073517686488470140214704145,-19202296171456827532145188436502181976706338870756709598120346499900516686262344570395341157847894821232,271657824958419607819808239196917,-121126761417036145029229920920614788825996530827721510011479808702973055747299205641220788674967547022881,218236,35,3⟩
private def box110833a1 := curve110833a1.asBox
private theorem pass110833a1 : window curve110833a1 box110833a1 qs29 0 4=true := by decide +kernel
private theorem no110833a1 {u v:ℤ} : ¬ Parameters curve110833a1 u v := by
  apply misses (b:=box110833a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110833a1
private def shape110833o0 : Shape 110833:=doubleShape curve110833a0 curve110833a1 137 809 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no110833a0 no110833a1
private def shape110833o1 : Shape 110833:=badShape 110833 137 18211671 32090536 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic110833 : PowerfulEuclid.Cube.Primitive.SquareGoal 110833:=squareGoal (by decide +kernel) (clearNorm 110833 137 (by norm_num) (by decide) (by decide) [shape110833o0,shape110833o1] (by decide +kernel))
private def curve110849a0 : Chart := ⟨110849,35971868,8251175,107535922552881962199747,27382883278304186426222,583448130543060709938268880,30891442869429921030592,7866178615578647399275,2916278616,488782776889786111211329981829677001,107986913,18099142830287016506376980326948607,218212,14,7⟩
private def box110849a0 := curve110849a0.asBox
private theorem pass110849a0 : window curve110849a0 box110849a0 qs29 0 8=true := by decide +kernel
private theorem no110849a0 {u v:ℤ} : ¬ Parameters curve110849a0 u v := by
  apply misses (b:=box110849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110849a0
private def shape110849o0 : Shape 110849:=primeShape curve110849a0 (by
  constructor
  · change Nat.Prime 110849;norm_num
  · decide +kernel) no110849a0
theorem viaConic110849 : PowerfulEuclid.Cube.Primitive.SquareGoal 110849:=squareGoal (by decide +kernel) (clearNorm 110849 110849 (by norm_num) (by decide) (by decide) [shape110849o0] (by decide +kernel))
private def ws : Array ℕ:=#[211,7,3,0,109,3,0,5,3,47,13,3,5,11,3,7,0,3,0,239,3,71,5,3,11,0,3,5,179,3,0,0]
private def accepted : List ℕ:=[110401,110449,110609,110641,110753,110833,110849]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6897+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6897 {b : ℕ} (lo : 110353≤b) (hi : b<110865) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6897,by omega⟩
  have eq : 16*(6897+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic110401
  · have sz:(110449:ℕ).primeFactors.card=3:=by decide +kernel
    omega
  · exact viaConic110609
  · exact viaConic110641
  · exact viaConic110753
  · exact viaConic110833
  · exact viaConic110849
#print axioms conicRange6897
end PrimeQuartic191889.AllSmall
