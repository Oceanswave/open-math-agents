import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve139537a0 : Chart := ⟨139537,37064953,36647712,1667479486366513,8198174564352,10102187403015090139,-480521546953635,-2362487548463,-116497,339142743508528741752993,822232,-2393658345541126418612041,183616,24,3⟩
private def box139537a0 := curve139537a0.asBox
private theorem pass139537a0 : window curve139537a0 box139537a0 qs29 0 4=true := by decide +kernel
private theorem no139537a0 {u v:ℤ} : ¬ Parameters curve139537a0 u v := by
  apply misses (b:=box139537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139537a0
private def shape139537o0 : Shape 139537:=primeShape curve139537a0 (by
  constructor
  · change Nat.Prime 139537;norm_num
  · decide +kernel) no139537a0
theorem viaConic139537 : PowerfulEuclid.Cube.Primitive.SquareGoal 139537:=squareGoal (by decide +kernel) (clearNorm 139537 139537 (by norm_num) (by decide) (by decide) [shape139537o0] (by decide +kernel))
private def shape139553o0 : Shape 139553:=badShape 139553 17 17814391 48994364 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape139553o1 : Shape 139553:=badShape 139553 17 22660076 46950199 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic139553 : PowerfulEuclid.Cube.Primitive.SquareGoal 139553:=squareGoal (by decide +kernel) (clearNorm 139553 17 (by norm_num) (by decide) (by decide) [shape139553o0,shape139553o1] (by decide +kernel))
private def shape139649o0 : Shape 139649:=badShape 139649 73 2991040 52100543 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve139649a0 : Chart := ⟨139649,26133055,45171632,9615537372380920887369483757056647969108538289,2195211768210472113954111902324076242858729055,19578362073623947198707619686791754434963323088200,-1651973889822210930734891805185041818645222528,-377142990898302720148502445059421452982664751,318824962331809714949,-1072403670096173658173033392010552727893386724927437900702024037744989,-661924184600134188695,2226456547501575941040510744757534335601463473587246385729520613523346,183505,20,11⟩
private def box139649a0 := curve139649a0.asBox
private theorem pass139649a0 : window curve139649a0 box139649a0 qs29 0 12=true := by decide +kernel
private theorem no139649a0 {u v:ℤ} : ¬ Parameters curve139649a0 u v := by
  apply misses (b:=box139649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139649a0
private def curve139649a1 : Chart := ⟨139649,26133055,45171632,348911898064250496630512809978098577630209301949412496662592647048824,79656027015122208724041575174716248145734189028175725650661675997655,710425554760845060021074740455074850397299817183305181437431260751371415,-60181854376788609733306629700758077787804475636620720067755655707943,-13739420881470942611547921255521053098125715091032005351780508746536,43688921568584559902905368954586,-5353523159513538727996067771157468736429080175167277155223089986910391783188997793325445227501090149911,156904421191868853634845470231613,-19226646539262492345953688399902176607401517317029062577700203016837481242021271796661952586535124215697,183505,29,7⟩
private def box139649a1 := curve139649a1.asBox
private theorem pass139649a1 : window curve139649a1 box139649a1 qs29 0 8=true := by decide +kernel
private theorem no139649a1 {u v:ℤ} : ¬ Parameters curve139649a1 u v := by
  apply misses (b:=box139649a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139649a1
private def shape139649o1 : Shape 139649:=doubleShape curve139649a0 curve139649a1 73 1913 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no139649a0 no139649a1
theorem viaConic139649 : PowerfulEuclid.Cube.Primitive.SquareGoal 139649:=squareGoal (by decide +kernel) (clearNorm 139649 73 (by norm_num) (by decide) (by decide) [shape139649o0,shape139649o1] (by decide +kernel))
private def curve139681a0 : Chart := ⟨139681,14317615,50202504,3252256004,1453977,12286782296921,-1405327865,-628276,137,-727363768140835,690,-3663364963629023,183474,34,3⟩
private def box139681a0 := curve139681a0.asBox
private theorem pass139681a0 : window curve139681a0 box139681a0 qs29 0 4=true := by decide +kernel
private theorem no139681a0 {u v:ℤ} : ¬ Parameters curve139681a0 u v := by
  apply misses (b:=box139681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139681a0
private def shape139681o0 : Shape 139681:=primeShape curve139681a0 (by
  constructor
  · change Nat.Prime 139681;norm_num
  · decide +kernel) no139681a0
theorem viaConic139681 : PowerfulEuclid.Cube.Primitive.SquareGoal 139681:=squareGoal (by decide +kernel) (clearNorm 139681 139681 (by norm_num) (by decide) (by decide) [shape139681o0] (by decide +kernel))
private def curve139697a0 : Chart := ⟨139697,34619447,39086008,32222605781481295428,5169290155060933127,148321281722017695707917,13747933629503449897,2205503131725813640,24500211,1550422502968791062283354428708,-44205572,-2797417278790256420923203828725,183458,19,5⟩
private def box139697a0 := curve139697a0.asBox
private theorem pass139697a0 : window curve139697a0 box139697a0 qs29 0 6=true := by decide +kernel
private theorem no139697a0 {u v:ℤ} : ¬ Parameters curve139697a0 u v := by
  apply misses (b:=box139697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139697a0
private def shape139697o0 : Shape 139697:=primeShape curve139697a0 (by
  constructor
  · change Nat.Prime 139697;norm_num
  · decide +kernel) no139697a0
theorem viaConic139697 : PowerfulEuclid.Cube.Primitive.SquareGoal 139697:=squareGoal (by decide +kernel) (clearNorm 139697 139697 (by norm_num) (by decide) (by decide) [shape139697o0] (by decide +kernel))
private def curve139729a0 : Chart := ⟨139729,49120433,17756100,14312377893702711393,4078751692507864432,84686321355969317042855,-6536209454956530607,-1862693647064739311,21253090,-821957790133895058571990636907,-29550293,1142849982383225602115009389875,183427,11,7⟩
private def box139729a0 := curve139729a0.asBox
private theorem pass139729a0 : window curve139729a0 box139729a0 qs29 0 8=true := by decide +kernel
private theorem no139729a0 {u v:ℤ} : ¬ Parameters curve139729a0 u v := by
  apply misses (b:=box139729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139729a0
private def shape139729o0 : Shape 139729:=primeShape curve139729a0 (by
  constructor
  · change Nat.Prime 139729;norm_num
  · decide +kernel) no139729a0
theorem viaConic139729 : PowerfulEuclid.Cube.Primitive.SquareGoal 139729:=squareGoal (by decide +kernel) (clearNorm 139729 139729 (by norm_num) (by decide) (by decide) [shape139729o0] (by decide +kernel))
private def curve139921a0 : Chart := ⟨139921,37218456,36798695,2986657224831641308,40374192019627125,17973809220081506431728,-711718187677052045,-9621139826233028,4934353,-21134550973696346862758251704,-21139146,90542034320894600771061301345,183238,12,7⟩
private def box139921a0 := curve139921a0.asBox
private theorem pass139921a0 : window curve139921a0 box139921a0 qs29 0 8=true := by decide +kernel
private theorem no139921a0 {u v:ℤ} : ¬ Parameters curve139921a0 u v := by
  apply misses (b:=box139921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139921a0
private def shape139921o0 : Shape 139921:=primeShape curve139921a0 (by
  constructor
  · change Nat.Prime 139921;norm_num
  · decide +kernel) no139921a0
theorem viaConic139921 : PowerfulEuclid.Cube.Primitive.SquareGoal 139921:=squareGoal (by decide +kernel) (clearNorm 139921 139921 (by norm_num) (by decide) (by decide) [shape139921o0] (by decide +kernel))
private def curve139969a0 : Chart := ⟨139969,45481680,25953697,4041343135227541,724409753830920,23811689983330349520,-1458229823716329,-261387333933419,-309016,2655042247600334615489365,-328917,2826030143921218515296669,183191,19,4⟩
private def box139969a0 := curve139969a0.asBox
private theorem pass139969a0 : window curve139969a0 box139969a0 qs29 0 5=true := by decide +kernel
private theorem no139969a0 {u v:ℤ} : ¬ Parameters curve139969a0 u v := by
  apply misses (b:=box139969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139969a0
private def shape139969o0 : Shape 139969:=primeShape curve139969a0 (by
  constructor
  · change Nat.Prime 139969;norm_num
  · decide +kernel) no139969a0
theorem viaConic139969 : PowerfulEuclid.Cube.Primitive.SquareGoal 139969:=squareGoal (by decide +kernel) (clearNorm 139969 139969 (by norm_num) (by decide) (by decide) [shape139969o0] (by decide +kernel))
private def shape140033o0 : Shape 140033:=badShape 140033 233 26581984 45159041 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape140033o1 : Shape 140033:=badShape 140033 233 33772336 40067071 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic140033 : PowerfulEuclid.Cube.Primitive.SquareGoal 140033:=squareGoal (by decide +kernel) (clearNorm 140033 233 (by norm_num) (by decide) (by decide) [shape140033o0,shape140033o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,5,7,3,13,0,3,0,0,3,0,5,3,11,43,3,5,13,3,61,59,3,0,7,3,0,5,3,163,0]
private def accepted : List ℕ:=[139537,139553,139649,139681,139697,139729,139921,139969,140033]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8721+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8721 {b : ℕ} (lo : 139537≤b) (hi : b<140049) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8721,by omega⟩
  have eq : 16*(8721+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic139537
  · exact viaConic139553
  · exact viaConic139649
  · exact viaConic139681
  · exact viaConic139697
  · exact viaConic139729
  · exact viaConic139921
  · exact viaConic139969
  · exact viaConic140033
#print axioms conicRange8721
end PrimeQuartic191889.AllSmall
