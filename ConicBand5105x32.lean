import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape81713o0 : Shape 81713:=badShape 81713 41 6923576 22308361 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape81713o1 : Shape 81713:=badShape 81713 41 8294231 21835856 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic81713 : PowerfulEuclid.Cube.Primitive.SquareGoal 81713:=squareGoal (by decide +kernel) (clearNorm 81713 41 (by norm_num) (by decide) (by decide) [shape81713o0,shape81713o1] (by decide +kernel))
private def curve81761a0 : Chart := ⟨81761,6530420,22448041,11540372868729594,127105618218215,28350688309022385020,4078139293116961,44916609014964,-854188,-8557743941618521050861719,-1086331,-10883485291109673270642601,274169,17,16⟩
private def box81761a0 := curve81761a0.asBox
private theorem pass81761a0 : window curve81761a0 box81761a0 qs29 0 17=true := by decide +kernel
private theorem no81761a0 {u v:ℤ} : ¬ Parameters curve81761a0 u v := by
  apply misses (b:=box81761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81761a0
private def shape81761o0 : Shape 81761:=primeShape curve81761a0 (by
  constructor
  · change Nat.Prime 81761;norm_num
  · decide +kernel) no81761a0
theorem viaConic81761 : PowerfulEuclid.Cube.Primitive.SquareGoal 81761:=squareGoal (by decide +kernel) (clearNorm 81761 81761 (by norm_num) (by decide) (by decide) [shape81761o0] (by decide +kernel))
private def shape81889o0 : Shape 81889:=badShape 81889 17 9336745 21493188 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve81889a0 : Chart := ⟨81889,20443113,11454740,1374851480911855067675102546934599207680991983613,329765669184195249882862247975902303429797267423,5102170521351507513089776327325357701627587996266580,6208907657876627932271391582794545226584873943,1489240559529083880316922839958430041797488530,-1484223384591879208267,-34199019439530744271850670867592370024009941464317541088352237054968665,-22695762662532926779935,-522948793657745718415829200222744417566399561314713575374415026815395928,273847,23,9⟩
private def box81889a0 := curve81889a0.asBox
private theorem pass81889a0 : window curve81889a0 box81889a0 qs29 0 10=true := by decide +kernel
private theorem no81889a0 {u v:ℤ} : ¬ Parameters curve81889a0 u v := by
  apply misses (b:=box81889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81889a0
private def curve81889a1 : Chart := ⟨81889,20443113,11454740,1255531078584170711971290248052445689813505385327320384313751739969,301146016060960382566850497457427346929117831766695695383506934773,4659364118547480245829331678575046375191284529638131015582259937205584,-170907931377484011664649748885462315635199606958556563591208022630,-40993204808270214286288760075232834011383754590938024565867839581,4421354629065827329451147813201,-2804250147513098186250176095557700558356700561914449458953934307373139734632476235601614664409009731,20822542528874160864570307829821,-13206725733857383071228380750199262381790538715989535612207950980659926644788261494976933882723408150,273847,36,5⟩
private def box81889a1 := curve81889a1.asBox
private theorem pass81889a1 : window curve81889a1 box81889a1 qs29 0 6=true := by decide +kernel
private theorem no81889a1 {u v:ℤ} : ¬ Parameters curve81889a1 u v := by
  apply misses (b:=box81889a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81889a1
private def shape81889o1 : Shape 81889:=doubleShape curve81889a0 curve81889a1 17 4817 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no81889a0 no81889a1
theorem viaConic81889 : PowerfulEuclid.Cube.Primitive.SquareGoal 81889:=squareGoal (by decide +kernel) (clearNorm 81889 17 (by norm_num) (by decide) (by decide) [shape81889o0,shape81889o1] (by decide +kernel))
private def curve81937a0 : Chart := ⟨81937,18289287,14683328,40062839368906549012109,670501630678354362261,168990529557839698149805476,-9478051713421452675647,-158627027679798360274,-2301806992,92025592016304006060214452632803965,-780454811,31202362436931745999435006168841923,273727,13,13⟩
private def box81937a0 := curve81937a0.asBox
private theorem pass81937a0 : window curve81937a0 box81937a0 qs29 0 14=true := by decide +kernel
private theorem no81937a0 {u v:ℤ} : ¬ Parameters curve81937a0 u v := by
  apply misses (b:=box81937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81937a0
private def shape81937o0 : Shape 81937:=primeShape curve81937a0 (by
  constructor
  · change Nat.Prime 81937;norm_num
  · decide +kernel) no81937a0
theorem viaConic81937 : PowerfulEuclid.Cube.Primitive.SquareGoal 81937:=squareGoal (by decide +kernel) (clearNorm 81937 81937 (by norm_num) (by decide) (by decide) [shape81937o0] (by decide +kernel))
private def curve81953a0 : Chart := ⟨81953,23461009,38936,375555327385,236397551,1819058769451664,8762409779,5515598,-857,-36372837688340691,-43972,-1866261865614605443,273687,86,1⟩
private def box81953a0 := curve81953a0.asBox
private theorem pass81953a0 : window curve81953a0 box81953a0 qs29 0 2=true := by decide +kernel
private theorem no81953a0 {u v:ℤ} : ¬ Parameters curve81953a0 u v := by
  apply misses (b:=box81953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81953a0
private def shape81953o0 : Shape 81953:=primeShape curve81953a0 (by
  constructor
  · change Nat.Prime 81953;norm_num
  · decide +kernel) no81953a0
theorem viaConic81953 : PowerfulEuclid.Cube.Primitive.SquareGoal 81953:=squareGoal (by decide +kernel) (clearNorm 81953 81953 (by norm_num) (by decide) (by decide) [shape81953o0] (by decide +kernel))
private def curve82129a0 : Chart := ⟨82129,21021660,10586033,141408,24167,579415782,65353,11169,1,267782301,-6,-1606693805,273247,17,11⟩
private def box82129a0 := curve82129a0.asBox
private theorem pass82129a0 : window curve82129a0 box82129a0 qs29 0 12=true := by decide +kernel
private theorem no82129a0 {u v:ℤ} : ¬ Parameters curve82129a0 u v := by
  apply misses (b:=box82129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82129a0
private def shape82129o0 : Shape 82129:=primeShape curve82129a0 (by
  constructor
  · change Nat.Prime 82129;norm_num
  · decide +kernel) no82129a0
theorem viaConic82129 : PowerfulEuclid.Cube.Primitive.SquareGoal 82129:=squareGoal (by decide +kernel) (clearNorm 82129 82129 (by norm_num) (by decide) (by decide) [shape82129o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,0,3,5,0,3,263,7,3,223,23,3,0,5,3,0,0,3,5,43,3,7,11,3,79,53,3,0,5,3,37]
private def accepted : List ℕ:=[81713,81761,81889,81937,81953,82129]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5105+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5105 {b : ℕ} (lo : 81681≤b) (hi : b<82193) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5105,by omega⟩
  have eq : 16*(5105+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic81713
  · exact viaConic81761
  · exact viaConic81889
  · exact viaConic81937
  · exact viaConic81953
  · exact viaConic82129
#print axioms conicRange5105
end PrimeQuartic191889.AllSmall
