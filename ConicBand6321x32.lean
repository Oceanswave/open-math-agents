import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve101201a0 : Chart := ⟨101201,32072249,2799160,96596537325704859459023119470724152557691353,77871291815212638960985705021506987301561625,250334618230955422543974099294735413860402111996,4109533755083182176187061277453818050832774,3312900349497221863075119790964137654310767,-39927645984487205623,-425231678811250177468054845964253093040765347682672178998444551825,99394357597502525974,1058555507178482094560760587620589514657203836993040056330712082163,233636,31,10⟩
private def box101201a0 := curve101201a0.asBox
private theorem pass101201a0 : window curve101201a0 box101201a0 qs29 0 11=true := by decide +kernel
private theorem no101201a0 {u v:ℤ} : ¬ Parameters curve101201a0 u v := by
  apply misses (b:=box101201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101201a0
private def curve101201a1 : Chart := ⟨101201,32072249,2799160,75018132399037214349546734597709577031744081557919107555299276161,60475862191387331461832327142641272498262972640152653546243295375,194413133787868934975374256470843314142023058789913173487513734564052,-14774045635862457525412038806780221923351005653916448875776025180,-11910095856973803720250208778412677128571884500062632409746809059,530954566703267403246927236796,-20329006252668505092235696491354134792790500033692518205594558467281681231608494793297049720858839,648832166578665787931027278289,-24842263346953486459412460575637201844253388585239928527056688717118233423250483795338085594582782,233636,83,3⟩
private def box101201a1 := curve101201a1.asBox
private theorem pass101201a1 : window curve101201a1 box101201a1 qs29 0 4=true := by decide +kernel
private theorem no101201a1 {u v:ℤ} : ¬ Parameters curve101201a1 u v := by
  apply misses (b:=box101201a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101201a1
private def shape101201o0 : Shape 101201:=doubleShape curve101201a0 curve101201a1 17 5953 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no101201a0 no101201a1
private def shape101201o1 : Shape 101201:=badShape 101201 17 6016295 31627024 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic101201 : PowerfulEuclid.Cube.Primitive.SquareGoal 101201:=squareGoal (by decide +kernel) (clearNorm 101201 17 (by norm_num) (by decide) (by decide) [shape101201o0,shape101201o1] (by decide +kernel))
private def curve101281a0 : Chart := ⟨101281,26985871,17626320,450396129688052495,156780481687458057,1523693561237540608036,-217815676870824138,-75820471109597527,5525769,-4071785037443205119085119830,1731775,-1276096690472983316006085921,233497,16,13⟩
private def box101281a0 := curve101281a0.asBox
private theorem pass101281a0 : window curve101281a0 box101281a0 qs29 0 14=true := by decide +kernel
private theorem no101281a0 {u v:ℤ} : ¬ Parameters curve101281a0 u v := by
  apply misses (b:=box101281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101281a0
private def shape101281o0 : Shape 101281:=primeShape curve101281a0 (by
  constructor
  · change Nat.Prime 101281;norm_num
  · decide +kernel) no101281a0
theorem viaConic101281 : PowerfulEuclid.Cube.Primitive.SquareGoal 101281:=squareGoal (by decide +kernel) (clearNorm 101281 101281 (by norm_num) (by decide) (by decide) [shape101281o0] (by decide +kernel))
private def curve101377a0 : Chart := ⟨101377,30112588,11623833,14848411328648940518266699219,981776503589513140292853564,79190637374815960909508813020658,-3279440852703112081592946966,-216836529028754485662237917,1482100577921,-25922168405892771880992471220421316188759424,122073246228,-2135079962666947900646805858310509784995713,233331,11,10⟩
private def box101377a0 := curve101377a0.asBox
private theorem pass101377a0 : window curve101377a0 box101377a0 qs29 0 11=true := by decide +kernel
private theorem no101377a0 {u v:ℤ} : ¬ Parameters curve101377a0 u v := by
  apply misses (b:=box101377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101377a0
private def shape101377o0 : Shape 101377:=primeShape curve101377a0 (by
  constructor
  · change Nat.Prime 101377;norm_num
  · decide +kernel) no101377a0
theorem viaConic101377 : PowerfulEuclid.Cube.Primitive.SquareGoal 101377:=squareGoal (by decide +kernel) (clearNorm 101377 101377 (by norm_num) (by decide) (by decide) [shape101377o0] (by decide +kernel))
private def shape101393o0 : Shape 101393:=badShape 101393 41 10275631 30606964 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve101393a0 : Chart := ⟨101393,30437201,10768084,5853541293390071687853752838232394186271842247,1599736948976236865511043822711435874798053960,27628564726118798360532499821003301041357195551743,-2578355617916197153092802349425630525961372053,-704648783162882117532852043730093581206559457,-242270277544356128561,2948374128804311491403659053804866399765362420805511441542840482373610,-1812729268951039773538,22060502564632922670187495380632513110823819111927417582882347985728421,233304,35,4⟩
private def box101393a0 := curve101393a0.asBox
private theorem pass101393a0 : window curve101393a0 box101393a0 qs29 0 5=true := by decide +kernel
private theorem no101393a0 {u v:ℤ} : ¬ Parameters curve101393a0 u v := by
  apply misses (b:=box101393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101393a0
private def curve101393a1 : Chart := ⟨101393,30437201,10768084,55813851905207278226227874844217128259266232503779807980175688287,15253583545780864315635030204092153248273965137787056648540191040,263439949030260729170479364417519900224647809183606404781381348446423,4317369788219688699144275388057683574391752968881688501114399295,1179910694472157280424016426077516959349369455714370333779622623,2605232289772396062484572653971,53089096992890423700817334238062250261650025803286583927516874099654945451002755232741718686823601,-931501672077819147688913864731,-18982024294770019736383563262504697933263466932411124578635664384239761492528162167213171561581092,233304,12,11⟩
private def box101393a1 := curve101393a1.asBox
private theorem pass101393a1 : window curve101393a1 box101393a1 qs29 0 12=true := by decide +kernel
private theorem no101393a1 {u v:ℤ} : ¬ Parameters curve101393a1 u v := by
  apply misses (b:=box101393a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101393a1
private def shape101393o1 : Shape 101393:=doubleShape curve101393a0 curve101393a1 41 2473 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no101393a0 no101393a1
theorem viaConic101393 : PowerfulEuclid.Cube.Primitive.SquareGoal 101393:=squareGoal (by decide +kernel) (clearNorm 101393 41 (by norm_num) (by decide) (by decide) [shape101393o0,shape101393o1] (by decide +kernel))
private def curve101489a0 : Chart := ⟨101489,20628065,24896212,5743378576141,16186792960,25996367053795325,-2057254227577,-5798041659,-10040,93490373053614834129,-42751,398088340479590415722,233138,25,5⟩
private def box101489a0 := curve101489a0.asBox
private theorem pass101489a0 : window curve101489a0 box101489a0 qs29 0 6=true := by decide +kernel
private theorem no101489a0 {u v:ℤ} : ¬ Parameters curve101489a0 u v := by
  apply misses (b:=box101489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101489a0
private def shape101489o0 : Shape 101489:=primeShape curve101489a0 (by
  constructor
  · change Nat.Prime 101489;norm_num
  · decide +kernel) no101489a0
theorem viaConic101489 : PowerfulEuclid.Cube.Primitive.SquareGoal 101489:=squareGoal (by decide +kernel) (clearNorm 101489 101489 (by norm_num) (by decide) (by decide) [shape101489o0] (by decide +kernel))
private def curve101537a0 : Chart := ⟨101537,29960908,12213367,1711721493928383671326,92357487087462229,9369168218714200095239012,-452630919671526253017,-24422112164409242,174854704,-433201019994615735291365614752791,648947991,-1607763046653046933380296793961595,233055,13,8⟩
private def box101537a0 := curve101537a0.asBox
private theorem pass101537a0 : window curve101537a0 box101537a0 qs29 0 9=true := by decide +kernel
private theorem no101537a0 {u v:ℤ} : ¬ Parameters curve101537a0 u v := by
  apply misses (b:=box101537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass101537a0
private def shape101537o0 : Shape 101537:=primeShape curve101537a0 (by
  constructor
  · change Nat.Prime 101537;norm_num
  · decide +kernel) no101537a0
theorem viaConic101537 : PowerfulEuclid.Cube.Primitive.SquareGoal 101537:=squareGoal (by decide +kernel) (clearNorm 101537 101537 (by norm_num) (by decide) (by decide) [shape101537o0] (by decide +kernel))
private def ws : Array ℕ:=#[19,13,3,5,0,3,11,103,3,0,7,3,107,5,3,0,0,3,5,19,3,47,0,3,7,0,3,13,5,3,307,7]
private def accepted : List ℕ:=[101201,101281,101377,101393,101489,101537]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6321+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6321 {b : ℕ} (lo : 101137≤b) (hi : b<101649) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6321,by omega⟩
  have eq : 16*(6321+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic101201
  · exact viaConic101281
  · exact viaConic101377
  · exact viaConic101393
  · exact viaConic101489
  · exact viaConic101537
#print axioms conicRange6321
end PrimeQuartic191889.AllSmall
