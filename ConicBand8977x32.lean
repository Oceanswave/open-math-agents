import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape143713o0 : Shape 143713:=badShape 143713 137 3239324 54384489 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve143713a0 : Chart := ⟨143713,45531684,29917079,357747133378609857284379520178162199985151965,161481973751059410158886881915515833600654624,1087830967750104770906659948245298325967260132706,-173723294545248278782969132643573662712920049,-78416227195912114765478418718564325955142955,-51554666814147316171,27233991449801932806550259530810431328115110845244967795579599805373,116526696285149866543,-61555766847330089154373013349987874604990594629569981672400751640278,179600,14,12⟩
private def box143713a0 := curve143713a0.asBox
private theorem pass143713a0 : window curve143713a0 box143713a0 qs29 0 13=true := by decide +kernel
private theorem no143713a0 {u v:ℤ} : ¬ Parameters curve143713a0 u v := by
  apply misses (b:=box143713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143713a0
private def curve143713a1 : Chart := ⟨143713,45531684,29917079,35070973702348291396750255662740513855294006858301011179228321522133,15830539301158013805410257197127382635290828747473239405271152446880,106643178108118800750367558385028761278826650010052964048872080617524434,-11441838479925224070830037450146896770151005906402061178602800256744,-5164683343873915487275169520854153822676741493126303373044996679043,-37419500180921620673251178608537,1301904267000522304195161530251475734777958360910573404991394128410989856545098866898594415660963462259,-11690437017965358204133503029537,406735252026423669126492303607976381230280531952114527215797613113028811162424883026604306831164282786,179600,16,11⟩
private def box143713a1 := curve143713a1.asBox
private theorem pass143713a1 : window curve143713a1 box143713a1 qs29 0 12=true := by decide +kernel
private theorem no143713a1 {u v:ℤ} : ¬ Parameters curve143713a1 u v := by
  apply misses (b:=box143713a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143713a1
private def shape143713o1 : Shape 143713:=doubleShape curve143713a0 curve143713a1 137 1049 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no143713a0 no143713a1
theorem viaConic143713 : PowerfulEuclid.Cube.Primitive.SquareGoal 143713:=squareGoal (by decide +kernel) (clearNorm 143713 137 (by norm_num) (by decide) (by decide) [shape143713o0,shape143713o1] (by decide +kernel))
private def curve143729a0 : Chart := ⟨143729,51773033,16991480,119691125504220163,12395802999084032,826634160368969341625,-41125247109052030,-4259133325924693,105797,-30049224681470310739182981,-5740283,1630396453606665971065809992,179585,12,5⟩
private def box143729a0 := curve143729a0.asBox
private theorem pass143729a0 : window curve143729a0 box143729a0 qs29 0 6=true := by decide +kernel
private theorem no143729a0 {u v:ℤ} : ¬ Parameters curve143729a0 u v := by
  apply misses (b:=box143729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143729a0
private def shape143729o0 : Shape 143729:=primeShape curve143729a0 (by
  constructor
  · change Nat.Prime 143729;norm_num
  · decide +kernel) no143729a0
theorem viaConic143729 : PowerfulEuclid.Cube.Primitive.SquareGoal 143729:=squareGoal (by decide +kernel) (clearNorm 143729 143729 (by norm_num) (by decide) (by decide) [shape143729o0] (by decide +kernel))
private def curve143761a0 : Chart := ⟨143761,23449384,49206375,101899215830836174930812943947430916763178333,21220846375672640584123007671284185659559670,141842067047389306679688795163697068308615024326,28454041359455377794318730494425115518777728,5925647567871800676411754087494651522505717,-30551050911720310513,-1210052803104889964170448841010224101425504909958628456869435044643,-32193308246935973641,-1275098620927638670603160491089653453665972221740946119774426981628,179555,27,11⟩
private def box143761a0 := curve143761a0.asBox
private theorem pass143761a0 : window curve143761a0 box143761a0 qs29 0 12=true := by decide +kernel
private theorem no143761a0 {u v:ℤ} : ¬ Parameters curve143761a0 u v := by
  apply misses (b:=box143761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143761a0
private def curve143761a1 : Chart := ⟨143761,23449384,49206375,34787273715567128515677164413911239077641876248018835823280818116349,7244564006969817808175303692876317550947126453127306622445268491830,48423324659836746990587797525488022094831325744050947068682209143310522,8632074833402701169800764925591191028189645898874570205949549476460,1797657935337278908011300482649041487618481964046697742616118684349,22255743364717486943604325184840,267418538584936597475043909857528203716729785935079368392680539234984371281122590890621423230009779899,22447887607423263012804138986139,269727287914934106275990931279882853688000375612916073404084767295843733666674615444686093141354288719,179555,22,14⟩
private def box143761a1 := curve143761a1.asBox
private theorem pass143761a1 : window curve143761a1 box143761a1 qs29 0 15=true := by decide +kernel
private theorem no143761a1 {u v:ℤ} : ¬ Parameters curve143761a1 u v := by
  apply misses (b:=box143761a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143761a1
private def shape143761o0 : Shape 143761:=doubleShape curve143761a0 curve143761a1 233 617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no143761a0 no143761a1
private def shape143761o1 : Shape 143761:=badShape 143761 233 31362120 44582041 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic143761 : PowerfulEuclid.Cube.Primitive.SquareGoal 143761:=squareGoal (by decide +kernel) (clearNorm 143761 233 (by norm_num) (by decide) (by decide) [shape143761o0,shape143761o1] (by decide +kernel))
private def curve143873a0 : Chart := ⟨143873,29315041,46029544,560202124396819359257,101026895825552976000,1921068433408021504959497,116593235282167952993,21026433356529140393,27736496,11089782610510643603929335474525,-205119333,-82012119057250130133189912369169,179450,13,10⟩
private def box143873a0 := curve143873a0.asBox
private theorem pass143873a0 : window curve143873a0 box143873a0 qs29 0 11=true := by decide +kernel
private theorem no143873a0 {u v:ℤ} : ¬ Parameters curve143873a0 u v := by
  apply misses (b:=box143873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143873a0
private def shape143873o0 : Shape 143873:=primeShape curve143873a0 (by
  constructor
  · change Nat.Prime 143873;norm_num
  · decide +kernel) no143873a0
theorem viaConic143873 : PowerfulEuclid.Cube.Primitive.SquareGoal 143873:=squareGoal (by decide +kernel) (clearNorm 143873 143873 (by norm_num) (by decide) (by decide) [shape143873o0] (by decide +kernel))
private def curve143953a0 : Chart := ⟨143953,46392281,28823904,62317737734566887,450959380736384,422533958365812231133,-8693391050497301,-62909315824809,845271,-49823602269851045352206654,-3247876,191442604851928829658587055,179375,26,2⟩
private def box143953a0 := curve143953a0.asBox
private theorem pass143953a0 : window curve143953a0 box143953a0 qs29 0 3=true := by decide +kernel
private theorem no143953a0 {u v:ℤ} : ¬ Parameters curve143953a0 u v := by
  apply misses (b:=box143953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143953a0
private def shape143953o0 : Shape 143953:=primeShape curve143953a0 (by
  constructor
  · change Nat.Prime 143953;norm_num
  · decide +kernel) no143953a0
theorem viaConic143953 : PowerfulEuclid.Cube.Primitive.SquareGoal 143953:=squareGoal (by decide +kernel) (clearNorm 143953 143953 (by norm_num) (by decide) (by decide) [shape143953o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,5,23,3,0,0,3,0,61,3,31,5,3,7,0,3,5,43,3,0,7,3,11,79,3,23,5,3,103,211,3]
private def accepted : List ℕ:=[143713,143729,143761,143873,143953]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8977+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8977 {b : ℕ} (lo : 143633≤b) (hi : b<144145) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8977,by omega⟩
  have eq : 16*(8977+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic143713
  · exact viaConic143729
  · exact viaConic143761
  · exact viaConic143873
  · exact viaConic143953
#print axioms conicRange8977
end PrimeQuartic191889.AllSmall
