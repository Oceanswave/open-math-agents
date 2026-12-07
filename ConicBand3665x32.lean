import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve58657a0 : Chart := ⟨58657,13581073,4168008,2862830353922004869,207893765356411904,10283941511059838325363,-1380210101297417126,-100228459066244787,-7689657,38125553251961883131659216646,-48530777,240617068208970434281088881213,351713,37,6⟩
private def box58657a0 := curve58657a0.asBox
private theorem pass58657a0 : window curve58657a0 box58657a0 qs29 0 7=true := by decide +kernel
private theorem no58657a0 {u v:ℤ} : ¬ Parameters curve58657a0 u v := by
  apply misses (b:=box58657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58657a0
private def shape58657o0 : Shape 58657:=primeShape curve58657a0 (by
  constructor
  · change Nat.Prime 58657;norm_num
  · decide +kernel) no58657a0
theorem viaConic58657 : PowerfulEuclid.Cube.Primitive.SquareGoal 58657:=squareGoal (by decide +kernel) (clearNorm 58657 58657 (by norm_num) (by decide) (by decide) [shape58657o0] (by decide +kernel))
private def shape58753o0 : Shape 58753:=badShape 58753 41 2625049 13997124 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape58753o1 : Shape 58753:=badShape 58753 41 6558004 12641319 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic58753 : PowerfulEuclid.Cube.Primitive.SquareGoal 58753:=squareGoal (by decide +kernel) (clearNorm 58753 41 (by norm_num) (by decide) (by decide) [shape58753o0,shape58753o1] (by decide +kernel))
private def shape58769o0 : Shape 58769:=badShape 58769 17 1847495 14126672 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve58769a0 : Chart := ⟨58769,13868647,3261400,117135640149764389535267901022252357394264,16039043488318044357412540125515732943411,417691226726411100352290925220151125232317665,-12963123560274786994858450970585588461035,-1775002913390453310333347214402632948206,-2057954236311066745,95128724029833126741094148812953446711025940945228870459426463,4446172461558821598,-205523867159862993057634180123132902134200986580472637704431675,351210,17,15⟩
private def box58769a0 := curve58769a0.asBox
private theorem pass58769a0 : window curve58769a0 box58769a0 qs29 0 16=true := by decide +kernel
private theorem no58769a0 {u v:ℤ} : ¬ Parameters curve58769a0 u v := by
  apply misses (b:=box58769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58769a0
private def curve58769a1 : Chart := ⟨58769,13868647,3261400,7070898380785248837927550839328442165267352850352332287313,968197607897871956587942751159828686673936257775476049151,25213950382712428649834166179542556209162478469023109748080964,-3367541024229311689157134365039335821571007932914323141874,-461107625732090498201778152262804242471052399770026605821,-786027903695095000117135195,9438808104177275170758871156493462342781197160096444663351340342901776997036612179257917,1121858505112426267353968167,-13471541022929018504007694198074086729230421397708284585395483036552426459246234921516452,351210,22,11⟩
private def box58769a1 := curve58769a1.asBox
private theorem pass58769a1 : window curve58769a1 box58769a1 qs29 0 12=true := by decide +kernel
private theorem no58769a1 {u v:ℤ} : ¬ Parameters curve58769a1 u v := by
  apply misses (b:=box58769a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58769a1
private def shape58769o1 : Shape 58769:=doubleShape curve58769a0 curve58769a1 17 3457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no58769a0 no58769a1
theorem viaConic58769 : PowerfulEuclid.Cube.Primitive.SquareGoal 58769:=squareGoal (by decide +kernel) (clearNorm 58769 17 (by norm_num) (by decide) (by decide) [shape58769o0,shape58769o1] (by decide +kernel))
private def curve58897a0 : Chart := ⟨58897,13968152,3032487,576372859097254587,172826740908980212,1902349957376895753388,281054276256942767,84274777719579415,7634517,7082044558839638583230080237,10279069,9535223339130321529454219256,350637,19,15⟩
private def box58897a0 := curve58897a0.asBox
private theorem pass58897a0 : window curve58897a0 box58897a0 qs29 0 16=true := by decide +kernel
private theorem no58897a0 {u v:ℤ} : ¬ Parameters curve58897a0 u v := by
  apply misses (b:=box58897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58897a0
private def shape58897o0 : Shape 58897:=primeShape curve58897a0 (by
  constructor
  · change Nat.Prime 58897;norm_num
  · decide +kernel) no58897a0
theorem viaConic58897 : PowerfulEuclid.Cube.Primitive.SquareGoal 58897:=squareGoal (by decide +kernel) (clearNorm 58897 58897 (by norm_num) (by decide) (by decide) [shape58897o0] (by decide +kernel))
private def curve58913a0 : Chart := ⟨58913,9417161,10760524,123675142001845995,7750018432,379526743707823541921,40360965635986352,2529192387,-1295805,-160494874001163572879597363,6247273,773770199208886489428765020,350566,22,14⟩
private def box58913a0 := curve58913a0.asBox
private theorem pass58913a0 : window curve58913a0 box58913a0 qs29 0 15=true := by decide +kernel
private theorem no58913a0 {u v:ℤ} : ¬ Parameters curve58913a0 u v := by
  apply misses (b:=box58913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58913a0
private def shape58913o0 : Shape 58913:=primeShape curve58913a0 (by
  constructor
  · change Nat.Prime 58913;norm_num
  · decide +kernel) no58913a0
theorem viaConic58913 : PowerfulEuclid.Cube.Primitive.SquareGoal 58913:=squareGoal (by decide +kernel) (clearNorm 58913 58913 (by norm_num) (by decide) (by decide) [shape58913o0] (by decide +kernel))
private def curve59009a0 : Chart := ⟨59009,13862873,3646060,1162454764747344075859,149572995602037651529,4141844952181398323482940,-549027437284736599257,-70643332500113556128,183434336,-358833065998668441557209874269377,-556052575,1087746463910140212239891447601791,350138,19,13⟩
private def box59009a0 := curve59009a0.asBox
private theorem pass59009a0 : window curve59009a0 box59009a0 qs29 0 14=true := by decide +kernel
private theorem no59009a0 {u v:ℤ} : ¬ Parameters curve59009a0 u v := by
  apply misses (b:=box59009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59009a0
private def shape59009o0 : Shape 59009:=primeShape curve59009a0 (by
  constructor
  · change Nat.Prime 59009;norm_num
  · decide +kernel) no59009a0
theorem viaConic59009 : PowerfulEuclid.Cube.Primitive.SquareGoal 59009:=squareGoal (by decide +kernel) (clearNorm 59009 59009 (by norm_num) (by decide) (by decide) [shape59009o0] (by decide +kernel))
private def shape59057o0 : Shape 59057:=badShape 59057 73 511423 14342708 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape59057o1 : Shape 59057:=badShape 59057 73 7454788 12263807 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic59057 : PowerfulEuclid.Cube.Primitive.SquareGoal 59057:=squareGoal (by decide +kernel) (clearNorm 59057 73 (by norm_num) (by decide) (by decide) [shape59057o0,shape59057o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,23,3,5,13,3,0,0,3,127,11,3,7,5,3,0,0,3,5,7,3,11,0,3,23,0,3,37,5,3,13]
private def accepted : List ℕ:=[58657,58753,58769,58897,58913,59009,59057]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3665+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3665 {b : ℕ} (lo : 58641≤b) (hi : b<59153) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3665,by omega⟩
  have eq : 16*(3665+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic58657
  · exact viaConic58753
  · exact viaConic58769
  · exact viaConic58897
  · exact viaConic58913
  · exact viaConic59009
  · exact viaConic59057
#print axioms conicRange3665
end PrimeQuartic191889.AllSmall
